import LeanGtk.Driver.Audio
import LeanGtk.Backend.Audio.Mac

/-! # Sound session on macOS (Plan.md §3.4, §4.15 M-9, M-10, §5.10)

Carries out what `Audio.Mac` decides (`docs/sound-plan.md`, sections 4.4, 4.5 and 8) with the
six calls of `c/macos/lgtk_audio.h`. Nothing here looks at a status or chooses what to do next.

**One program, two platforms.** `withSession` has the type and the meaning of that in
`Driver.Audio`, with the same `Config` and `Session`. The two are chosen as the display drivers
are, by the imports of the root: a root for `scripts/macos-lean.sh` imports `Driver.Mac` and this
module, any other root imports `Driver.Run` and `Driver.Audio`. With `open Driver.MacAudio` or
`open Driver.Audio` the code after it is the same: `withSession cfg fun sound => …`. No module
that a Linux root imports may import this one, and `LeanGtk.lean` does not: its foreign functions
exist only in programs that the script links.

**Threads.** One mutex holds the state and the native queues. The app's thread (`Session.handle`)
and the worker make every step and every native call inside it, so the calls of the shim are
serialised and the replies reach the machine in order. The callback of AudioToolbox runs on a
thread of its own, only in C, and takes no lock, so waiting for it (`flush`, `close`) ends. A
`start` may wait for the system to open the device.

**Waiting.** The worker lets the time since the last step pass (`advance`), then waits as long as
`Mac.State.nextTick` says, or without a timeout when nothing plays (M-10). `handle` lets the time
pass before its request and wakes the worker after it, which then asks for the new `nextTick`.

**Shutdown** is that of Linux: every stream is stopped, a held one at once and the others after a
drain; it is over when no stream is left on the device, or after `Pulse.Loop.shutdownLimit` (3 s).
Then the worker closes the native queues that are left. A queue is out of the list before it is
closed, so each is closed once, also after an exception. -/

namespace LeanGtk.Driver.MacAudio
open LeanGtk.Audio (Mac.Command Mac.Input Status StreamKey)
open Driver.Audio (Config Session withWorker pause)

private opaque Queue : Type
@[extern "lgtk_audio_lean_open"] private opaque openQueue
    (rate channels bits ring period : UInt32) : IO Queue
@[extern "lgtk_audio_lean_write"] private opaque write (q : @& Queue) (data : @& ByteArray) : IO UInt32
@[extern "lgtk_audio_lean_status"] private opaque status (q : @& Queue) : IO ByteArray
@[extern "lgtk_audio_lean_pause"] private opaque hold (q : @& Queue) (paused : Bool) : IO Unit
@[extern "lgtk_audio_lean_flush"] private opaque flush (q : @& Queue) : IO Unit
@[extern "lgtk_audio_lean_close"] private opaque closeQueue (q : @& Queue) : IO Unit

/-- What the two threads share. -/
private structure Shared (lim : Limits) where
  state : LeanGtk.Audio.Mac.State lim := .start lim
  /-- The clock at the last step. -/
  last : Nat
  /-- The native queues that are open. -/
  queues : List (StreamKey × Queue) := []
  /-- For the log, oldest first. -/
  notes : List String := []
  /-- The end of the shutdown, once it has begun. -/
  due : Option Nat := none

/-- Code that holds the mutex. -/
private abbrev Held (lim : Limits) := Std.AtomicT (Shared lim) IO

/-- One native call. An error is a reply. -/
private def exec {lim : Limits} (c : Mac.Command) : Held lim (Option Mac.Input) := do
  let call (k : StreamKey) (f : Queue → IO (Option Mac.Input)) : Held lim (Option Mac.Input) := do
    let some q := (← get).queues.lookup k | return some (.failed k "no native sound queue")
    try f q catch e => return some (.failed k e.toString)
  match c with
  | .open k spec ring period =>
    try
      let word (n : Nat) : UInt32 := (min n 0xffffffff).toUInt32  -- C refuses what is too large
      let q ← openQueue (word spec.rate) (word spec.channels.count) (word (8 * spec.format.width))
        (word ring) (word period)
      modify fun s => { s with queues := (k, q) :: s.queues }
      return some (.opened k none)
    catch e => return some (.opened k (some e.toString))
  | .write k bytes => call k fun q => return some (.wrote k (← write q bytes).toNat)
  | .status k => call k fun q => return some (.status k (← status q))
  | .pause k paused => call k fun q => do hold q paused; return none
  | .flush k => call k fun q => do flush q; return none
  | .close k =>
    let q ← modifyGet fun s => (s.queues.lookup k, { s with queues := s.queues.filter (·.1 != k) })
    if let some q := q then
      try closeQueue q catch e => modify fun s => { s with notes := s.notes ++ [e.toString] }
    return none

/-- The streams that went over to the silent device, and why. -/
private def failures {lim : Limits} (st : LeanGtk.Audio.Mac.State lim) : List (StreamKey × String) :=
  st.session.entries.filterMap fun e => e.stream.failure.map fun reason => (e.key, reason)

/-- One input with all its native calls. Gives the answer. -/
private def step {lim : Limits} (i : Mac.Input) : Held lim (Option Status) := do
  let st ← modifyGet fun s => (s.state, { s with state := .start lim })
  let old := failures st
  let r ← LeanGtk.Audio.Mac.run exec st i
  let new := (failures r.state).filter fun f => !old.contains f
  modify fun s => { s with
    state := r.state, notes := s.notes ++ r.log.toList.map toString ++ new.map (·.2) }
  return r.answer

/-- Let the time since the last step pass. -/
private def advance {lim : Limits} : Held lim Unit := do
  let t ← Posix.now
  let d ← modifyGet fun s => (t - s.last, { s with last := t })
  discard (step (.advance d))

/-- Close the native queues that are left. -/
private def closeAll {lim : Limits} : Held lim Unit := do
  for (k, _) in (← get).queues do discard (exec (.close k))

/-- The worker: returns when the shutdown is over. -/
private def serve {lim : Limits} (log : String → IO Unit) (m : Std.Mutex (Shared lim))
    (ear : Posix.Socket) : IO Unit := do
  repeat
    let (notes, over, wait) ← m.atomically do
      advance
      let s ← get
      let over := s.due.any fun due => s.state.lines.isEmpty || due ≤ s.last
      if over then closeAll
      let left := s.due.map (· - s.last)
      let notes ← modifyGet fun s => (s.notes, { s with notes := [] })
      return (notes, over, (s.state.nextTick.toList ++ left.toList).min?)
    for n in notes do try log n catch _ => pure ()
    if over then return
    discard (pause ear wait)

/-- Stop every stream and set the end of the shutdown. -/
private def shutdown {lim : Limits} : Held lim Unit := do
  advance
  for r in Pulse.Loop.Turn.stops (← get).state.session do discard (step (.request r))
  modify fun s => { s with due := some (s.last + Pulse.Loop.shutdownLimit) }

/-- Open a sound session for the time of `use`: `Driver.Audio.withSession` for macOS. Opens the
default output device when the first stream starts. A stream that the device refuses is silent.
Throws before `use` runs if a name in `cfg` is not one that Linux takes; macOS shows neither. -/
def withSession {α : Type} (cfg : Config) (use : Session → IO α) : IO α := do
  let names := { client := cfg.applicationName, stream := cfg.streamName }
  discard (checked (Pulse.Playback.State.start cfg.limits names (Pulse.Address.chooseCookie [])))
  let m ← Std.Mutex.new ({ last := ← Posix.now } : Shared cfg.limits)
  try
    withWorker (serve cfg.log m) (m.atomically shutdown) fun wake => use { handle := fun r => do
      let answer ← m.atomically do
        if (← get).due.isSome then return none
        advance
        step (.request r)
      wake
      return answer }
  finally m.atomically closeAll

end LeanGtk.Driver.MacAudio
