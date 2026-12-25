import LeanGtk.Driver.AudioSession
import LeanGtk.Driver.Worker
import LeanGtk.Backend.Audio.Mac
import LeanGtk.Backend.Pulse.Loop

/-! # Sound session on a device that takes frames (Plan.md §3.4, §4.15 M-9, M-10, §5.10)

Carries out what `Audio.Mac` decides (`docs/sound-plan.md`, sections 4.4, 4.5 and 8) with six native
calls. `Driver.MacAudio` gives those of AudioToolbox, `Driver.WinAudio` those of WASAPI; both shims
have the same contract and the same status. Nothing here looks at a status or chooses what to do
next.

**Threads.** One mutex holds the state and the native queues. The app's thread (`Session.handle`)
and the worker make every step and every native call inside it, so the calls of the shim are
serialised and the replies reach the machine in order. The device takes the frames on a
thread of its own, only in C, and takes no lock, so waiting for it (`flush`, `close`) ends. A
`start` may wait for the system to open the device.

**Waiting.** The worker lets the time since the last step pass (`advance`), then waits as long as
`Mac.State.nextTick` says, or without a timeout when nothing plays (M-10). `handle` lets the time
pass before its request and wakes the worker after it, which then asks for the new `nextTick`.

**Shutdown** is that of Linux: every stream is stopped, a held one at once and the others after a
drain; it is over when no stream is left on the device, or after `Pulse.Loop.shutdownLimit` (3 s).
Then the worker closes the native queues that are left. A queue is out of the list before it is
closed, so each is closed once, also after an exception. -/

namespace LeanGtk.Driver.DeviceAudio
open LeanGtk.Audio (Mac.Command Mac.Input Status StreamKey)
open Driver.Audio (Config Session)

/-- The calls for one native stream `Q`. An error of any of them ends the stream. -/
structure Device (Q : Type) where
  /-- Open and start: rate, channels, bits, frames of the ring and of one buffer. -/
  start : UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → IO Q
  /-- Put whole frames into the ring. Gives how many it took. -/
  write : Q → ByteArray → IO UInt32
  /-- The 64 bytes of the status. -/
  status : Q → IO ByteArray
  /-- Hold the device, or let it go on. -/
  hold : Q → Bool → IO Unit
  /-- Throw away what is not played yet. -/
  flush : Q → IO Unit
  /-- Stop and release. -/
  close : Q → IO Unit

/-- Run the last argument beside one thread that runs the first. That one gets an action that waits
for some nanoseconds, or without an end, until it is woken; the last one gets the action that wakes
it. At the end, also after an exception: the second argument, wake, join. -/
abbrev Worker (α : Type) :=
  ((Option Nat → IO Unit) → IO Unit) → IO Unit → (IO Unit → IO α) → IO α

/-- What the two threads share. -/
private structure Shared (Q : Type) (lim : Limits) where
  state : LeanGtk.Audio.Mac.State lim := .start lim
  /-- The clock at the last step. -/
  last : Nat
  /-- The native queues that are open. -/
  queues : List (StreamKey × Q) := []
  /-- For the log, oldest first. -/
  notes : List String := []
  /-- The end of the shutdown, once it has begun. -/
  due : Option Nat := none

/-- Code that holds the mutex. -/
private abbrev Held (Q : Type) (lim : Limits) := Std.AtomicT (Shared Q lim) IO

/-- One native call. An error is a reply. -/
private def exec {Q : Type} {lim : Limits} (native : Device Q) (c : Mac.Command) : Held Q lim (Option Mac.Input) := do
  let call (k : StreamKey) (f : Q → IO (Option Mac.Input)) : Held Q lim (Option Mac.Input) := do
    let some q := (← get).queues.lookup k | return some (.failed k "no native sound queue")
    try f q catch e => return some (.failed k e.toString)
  match c with
  | .open k spec ring period =>
    try
      let word (n : Nat) : UInt32 := (min n 0xffffffff).toUInt32  -- C refuses what is too large
      let q ← native.start (word spec.rate) (word spec.channels.count) (word (8 * spec.format.width))
        (word ring) (word period)
      modify fun s => { s with queues := (k, q) :: s.queues }
      return some (.opened k none)
    catch e => return some (.opened k (some e.toString))
  | .write k bytes => call k fun q => return some (.wrote k (← native.write q bytes).toNat)
  | .status k => call k fun q => return some (.status k (← native.status q))
  | .pause k paused => call k fun q => do native.hold q paused; return none
  | .flush k => call k fun q => do native.flush q; return none
  | .close k =>
    let q ← modifyGet fun s => (s.queues.lookup k, { s with queues := s.queues.filter (·.1 != k) })
    if let some q := q then
      try native.close q catch e => modify fun s => { s with notes := s.notes ++ [e.toString] }
    return none

/-- The streams that went over to the silent device, and why. -/
private def failures {lim : Limits} (st : LeanGtk.Audio.Mac.State lim) : List (StreamKey × String) :=
  st.session.entries.filterMap fun e => e.stream.failure.map fun reason => (e.key, reason)

/-- One input with all its native calls. Gives the answer. -/
private def step {Q : Type} {lim : Limits} (native : Device Q) (i : Mac.Input) : Held Q lim (Option Status) := do
  let st ← modifyGet fun s => (s.state, { s with state := .start lim })
  let old := failures st
  let r ← LeanGtk.Audio.Mac.run (exec native) st i
  let new := (failures r.state).filter fun f => !old.contains f
  modify fun s => { s with
    state := r.state, notes := s.notes ++ r.log.toList.map toString ++ new.map (·.2) }
  return r.answer

/-- Let the time since the last step pass. -/
private def advance {Q : Type} {lim : Limits} (native : Device Q) : Held Q lim Unit := do
  let t ← Posix.now
  let d ← modifyGet fun s => (t - s.last, { s with last := t })
  discard (step native (.advance d))

/-- Close the native queues that are left. -/
private def closeAll {Q : Type} {lim : Limits} (native : Device Q) : Held Q lim Unit := do
  for (k, _) in (← get).queues do discard (exec native (.close k))

/-- The worker: returns when the shutdown is over. -/
private def serve {Q : Type} {lim : Limits} (native : Device Q) (log : String → IO Unit)
    (m : Std.Mutex (Shared Q lim)) (pause : Option Nat → IO Unit) : IO Unit := do
  repeat
    let (notes, over, wait) ← m.atomically do
      advance native
      let s ← get
      let over := s.due.any fun due => s.state.lines.isEmpty || due ≤ s.last
      if over then closeAll native
      let left := s.due.map (· - s.last)
      let notes ← modifyGet fun s => (s.notes, { s with notes := [] })
      return (notes, over, (s.state.nextTick.toList ++ left.toList).min?)
    for n in notes do try log n catch _ => pure ()
    if over then return
    pause wait

/-- Stop every stream and set the end of the shutdown. -/
private def shutdown {Q : Type} {lim : Limits} (native : Device Q) : Held Q lim Unit := do
  advance native
  for r in Pulse.Loop.Turn.stops (← get).state.session do discard (step native (.request r))
  modify fun s => { s with due := some (s.last + Pulse.Loop.shutdownLimit) }

/-- Open a sound session on `native` for the time of `use`. A stream that the device refuses is
silent. Throws before `use` runs if a name in `cfg` is not one that Linux takes; the names are not
used otherwise. -/
def withDevice {Q α : Type} (native : Device Q) (worker : Worker α) (cfg : Config)
    (use : Session → IO α) : IO α := do
  let names := { client := cfg.applicationName, stream := cfg.streamName }
  discard (checked (Pulse.Playback.State.start cfg.limits names (Pulse.Address.chooseCookie [])))
  let m ← Std.Mutex.new ({ last := ← Posix.now } : Shared Q cfg.limits)
  try
    worker (serve native cfg.log m) (m.atomically (shutdown native)) fun wake => use { handle := fun r => do
      let answer ← m.atomically do
        if (← get).due.isSome then return none
        advance native
        step native (.request r)
      wake
      return answer }
  finally m.atomically (closeAll native)

end LeanGtk.Driver.DeviceAudio
