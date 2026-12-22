import LeanGtk.Driver.Worker
import LeanGtk.Driver.Posix
import LeanGtk.Backend.Pulse.Loop

/-! # Sound session on Linux (Plan.md §3.4, §4.11 C-0, §4.15 M-10, §5.10)

Carries out what `Pulse.Loop` decides (`docs/sound-plan.md`, sections 4.4 to 4.6). Nothing here
looks at a protocol byte or chooses what to do next.

**Threads.** The state is behind one mutex. The app's thread (`Session.handle`) and the worker
both call `Shared.step`: lock, read the clock, one pure step, unlock. The clock is read inside
the lock, so readings reach the machine in order. No system call that can wait runs inside it.

**Who carries out which `Op`.** `answer` belongs to the caller of the step that made it and is
returned. Every other `Op` goes to the end of `Shared.todo` under the same lock, and only the
worker takes from its front, one at a time. So the operations of all steps, whichever thread made
them, are carried out in the order of the steps: a `close` made by the app's thread while the
worker connects closes that connection, not a later one.

**Bytes** are not in that queue. They wait in the state; the worker alone offers them to the
socket and alone reports `wrote`. Between the two the app's thread may put more bytes behind
them, but never moves or drops any, except when the connection ends, and then the machine
ignores the report. The socket belongs to the scope of the worker's `connect` (`serve`).

**Waiting.** With an empty queue the worker polls its end of a socket pair and, while the
machine wants it, the server's socket. The app's thread writes one byte to the pair after each
step, so a step made after the worker looked at the plan ends the poll at once. The time is
rounded up to milliseconds. After every poll the pair is read and at least one step made, with
`tick` if nothing else happened. With no deadline the poll has no timeout: zero wake-ups.

**Shutdown.** `withWorker` always asks the machine to end, wakes the worker, joins it, and only
then closes the pair; the worker's scope has closed the server's socket before. The app waits at
most `Pulse.Loop.shutdownLimit` (3 s), 1 ms of rounding and the operation in progress (none waits
for the server; a cookie file on a dead network disk or a slow `Config.log` can take longer).

**Cookie files.** Only a regular file is opened, so a pipe or a device cannot block. The check
and the opening are two calls: whoever can replace the user's cookie file in between can.

**Other platforms.** `Session`, `withWorker` and `pause` know nothing of Linux. The macOS driver
(task 20.19b) holds an `Audio.Mac.State` in a mutex; its `handle` runs `.advance` and `.request`
inside it with the native calls and then wakes; its worker repeats: `.advance` inside the mutex,
then `pause ear nextTick`, until `stop` has set a flag in the same mutex. -/

namespace LeanGtk.Driver.Audio
open LeanGtk.Audio (Request Status)
open Pulse (Loop.Event Loop.Op)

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

/-! ## For every platform -/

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

/-! ## The sound server -/

/-- What the two threads share. -/
private structure Shared (lim : Limits) where
  state : Pulse.Loop.State lim
  /-- For the worker, oldest first. -/
  todo : List Loop.Op := []

/-- One step now. Queues the operations and returns the answer. -/
private def step {lim : Limits} (m : Std.Mutex (Shared lim)) (e : Loop.Event) :
    IO (Option Pulse.Loop.Answer) := m.atomically do
  let t ← Posix.now
  modifyGet fun s =>
    let turn := s.state.step t e
    (turn.ops.findSome? fun | .answer _ a => some a | _ => none,
      ⟨turn.state, s.todo ++ turn.ops.filter fun | .answer .. => false | _ => true⟩)

/-- At most `limit` bytes of each regular file; `none` for whatever cannot be read. -/
private def readCookies (paths : List String) (limit : Nat) : IO (List (Option ByteArray)) :=
  paths.mapM fun (name : String) => do
    let path : System.FilePath := name
    try
      unless (← System.FilePath.metadata path).type == .file do return none
      some <$> IO.FS.withFile path .read (·.read limit.toUSize)
    catch _ => return none

/-- The worker, with the socket if it has one. Returns at `close` (false) or `ended` (true). -/
private partial def serve {lim : Limits} (log : String → IO Unit) (m : Std.Mutex (Shared lim))
    (ear : Posix.Socket) (sock : Option Posix.Socket) : IO Bool := do
  let tell (event : IO Loop.Event) : IO Unit := do
    discard (step m (← try event catch e => pure (.closed (some e.toString))))
  let note (s : String) : IO Unit := do try log s catch _ => pure ()
  repeat
    let next : Loop.Op ⊕ (Pulse.Loop.Plan × ByteArray × Nat) ← m.atomically do
      modifyGet fun s => match s.todo with
        | op :: rest => (.inl op, { s with todo := rest })
        | [] => (.inr (s.state.plan, s.state.offer), s)
    match next with
    | .inl (.connect server) =>
      let ended ← Posix.withSoundServer server fun
        | .ok s => do tell (pure .opened); serve log m ear (some s)
        | .error e => do tell (pure (.refused e)); return false
      if ended then return true
    | .inl .close => if sock.isSome then return false
    | .inl .ended => return true
    | .inl (.readCookies paths limit) => tell (.cookies <$> readCookies paths limit)
    | .inl (.lost reason) => note reason
    | .inl (.log e) => note (toString e)
    | .inl (.answer ..) | .inl (.position ..) => pure ()  -- `step` returns the first; nobody asks for the second
    | .inr (plan, bytes, offset) =>
      let peer := if plan.read then sock else none
      let ready ← pause ear plan.wait peer plan.write
      let heard := ready.readable || ready.hangup || ready.error
      if let some s := peer then
        if heard then
          tell do match ← s.read Pulse.Loop.readLimit with
            | some b => return if b.isEmpty then .closed none else .received b
            | none => return .tick
        if ready.writable then tell (.wrote <$> s.write bytes offset)
      unless heard || ready.writable do tell (pure .tick)
  return true

/-- `withSession` with the server and the cookie files that `env` names. -/
def withSessionAt {α : Type} (env : Pulse.Env) (cfg : Config) (use : Session → IO α) : IO α := do
  let config : Pulse.Loop.Config := {
    playback := { client := cfg.applicationName, stream := cfg.streamName }
    server := Pulse.Address.server env, cookiePaths := Pulse.Address.cookiePaths env }
  let reads ← readCookies config.cookiePaths Pulse.Address.cookieReadLimit
  let m ← Std.Mutex.new
    { state := ← checked (Pulse.Loop.State.start cfg.limits config reads (← Posix.now)) }
  withWorker (fun ear => discard (serve cfg.log m ear none)) (discard (step m .shutdown))
    fun wake => use { handle := fun r => do
      let a ← step m (.request r)
      wake
      match a with
      | some (.status s) => return some s
      | _ => return none }

/-- Open a sound session for the time of `use`. Reads five environment variables and, once, the
cookie files they name; connects when the first stream starts. Without a server the sound is
silent. Throws before `use` runs if a name in `cfg` is not valid. -/
def withSession {α : Type} (cfg : Config) (use : Session → IO α) : IO α := do
  let env : Pulse.Env := {
    pulseServer := ← IO.getEnv "PULSE_SERVER", runtimeDir := ← IO.getEnv "XDG_RUNTIME_DIR"
    pulseCookie := ← IO.getEnv "PULSE_COOKIE", configHome := ← IO.getEnv "XDG_CONFIG_HOME"
    home := ← IO.getEnv "HOME" }
  withSessionAt env cfg use

end LeanGtk.Driver.Audio
