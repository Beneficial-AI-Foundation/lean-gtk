import LeanGtk.Driver.MacAudio

/-! # The sound driver of macOS on a fake device (Plan.md §4.15 M-8, M-10; docs/sound-plan.md §8)

The real driver, glue and shim; only AudioToolbox is a stand-in (`SoundFake.c`), which plays at
the real rate. Run by scripts/test-macos-driver.sh. A busy machine can make the device run dry in
the middle of a clip: that is reported, and silence between two frames is not an error here. -/
open LeanGtk LeanGtk.Audio
open Driver.Audio (Session)
open Driver.MacAudio

@[extern "lgtk_fake_fail"] opaque failCall (call nth : UInt32) : IO Unit
@[extern "lgtk_fake_stall"] opaque stall (on : Bool) : IO Unit
@[extern "lgtk_fake_count"] opaque count (what : UInt32) : IO Nat
@[extern "lgtk_fake_heard"] opaque heard (stream : UInt32) : IO ByteArray
@[extern "lgtk_fake_switches"] opaque switches : IO (Option Nat)

def require (what : String) (ok : Bool) : IO Unit :=
  unless ok do throw (.userError s!"macOS sound driver: {what}")

/-- Signed 16-bit mono without a silent frame. -/
def clip (frames : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (2 * frames)
  for i in [0:frames] do
    let v := i % 32000 + 1
    b := (b.push (v % 256).toUInt8).push (v / 256).toUInt8
  return b

/-- The frames of two bytes that are not silence. -/
def sound (b : ByteArray) (silence : UInt8) : ByteArray := Id.run do
  let mut out := .empty
  for i in [0:b.size / 2] do
    let (x, y) := (b.get! (2 * i), b.get! (2 * i + 1))
    if x != silence || y != silence then out := (out.push x).push y
  return out

def spec : Spec := { rate := 48000, channels := .mono, format := .s16le }
def long : StreamConfig := { maxQueue := 2000000000 }

/-- A session with its log and the time it took in milliseconds. -/
def session {α : Type} (use : Session → IO α) : IO (Except String α × List String × Nat) := do
  let log ← IO.mkRef []
  let start ← IO.monoMsNow
  let r ← (withSession { applicationName := "test", log := fun s => log.modify (s :: ·) } use).toBaseIO
  let r := match r with
    | .ok a => .ok a
    | .error e => .error e.toString
  return (r, ← log.get, (← IO.monoMsNow) - start)

/-- Everything that was opened is closed. -/
def balanced (what : String) (alive : Nat := 0) : IO Unit := do
  require s!"{what}: a stream was left open" ((← count 0) == (← count 1))
  require s!"{what}: {← count 3} native queues alive" ((← count 3) == alive)

/-- The planted failure reaches the app and the log with its reason, and the session ends soon. -/
def fails (what : String) (call nth : UInt32) (use : Session → IO Unit := fun _ => pure ()) : IO Unit := do
  failCall call nth
  let (r, log, ms) ← session fun s => do
    discard (s.handle (.start 0 spec long))
    discard (s.handle (.write 0 (clip 480)))
    use s
    let some st ← s.handle (.query 0) | throw (.userError "no answer")
    return st
  match r with
  | .ok { state := .failed reason, .. } =>
    require s!"{what}: reason {reason}" (reason.contains "OSStatus -50")
    require s!"{what}: log {log}" (log.contains reason)
  | .ok st => require s!"{what}: status {repr st}" false
  | .error e => require s!"{what}: {e}" false
  require s!"{what}: {ms} ms" (ms < 1500)
  balanced what

def main : IO Unit := do
  -- No stream: no native call.
  let (_, log, _) ← session fun s => s.handle (.query 0)
  require "an unused session" (log.isEmpty && (← count 0) == 0)
  -- Linux decides which names are valid; both platforms must say the same.
  let ran ← (withSession { applicationName := "a\x00b" } fun _ => pure ()).toBaseIO
  let linux := Pulse.Playback.State.start .default { client := "a\x00b", stream := "sound" }
    (Pulse.Address.chooseCookie [])
  require "a bad name" (ran.toOption.isNone && linux.toOption.isNone)

  -- A clip much longer than the ring is refilled and drained by the end of the scope, beside a
  -- stream of another format; the app does nothing meanwhile.
  let pcm := clip 24000
  let (r, log, ms) ← session fun s => do
    IO.sleep 50  -- the worker sleeps by now, so only a wake-up starts the sound
    discard (s.handle (.start 0 spec long))
    discard (s.handle (.start 1 { rate := 44100, channels := .stereo, format := .u8 } long))
    discard (s.handle (.write 0 pcm))
    discard (s.handle (.write 1 ⟨(Array.range 8000).map fun i => (i % 100 + 1).toUInt8⟩))
    IO.sleep 300
    let some st ← s.handle (.query 0) | throw (.userError "no answer")
    return (s, st)
  let .ok (old, st) := r | require "clip" false
  require s!"clip: log {log}" log.isEmpty
  require "clip: the sound differs" (sound (← heard 0) 0 == pcm)
  require "u8 clip: the sound differs"
    (sound (← heard 1) 128 == ⟨(Array.range 8000).map fun i => (i % 100 + 1).toUInt8⟩)
  require s!"clip: scope of {ms} ms for 500 ms of sound" (490 ≤ ms && ms < 2500)
  require s!"clip: status {repr st}" (st.accepted == 24000 && st.dropped == 0)
  -- One ring is 1920 frames: more has gone only if the worker was woken and refilled it.
  require s!"clip: only {st.delivered} frames after 300 ms" (st.delivered ≥ 5760)
  balanced "clip"
  IO.println s!"  500 ms clip heard in full, scope {ms} ms, underruns at 300 ms: {st.underruns}"

  -- After the scope the session is dead.
  require "answered after the scope" ((← old.handle (.start 5 spec)).isNone && (← count 0) == 2)

  -- Nothing plays: no looks and no wake-ups. No stream, one that is not fed, one that is held.
  let (r, _, ms) ← session fun s => do
    let quiet (what : String) : IO Unit := do
      let looks ← count 2
      let before ← switches
      IO.sleep 1000
      let after ← switches
      require s!"{what}: looks at the status" ((← count 2) == looks)
      match before, after with
      | some a, some b =>
        -- The sleep of this thread is one, and reading /proc may be another.
        require s!"{what}: {b - a} wake-ups" (b - a ≤ 2)
      | _, _ => IO.println s!"  {what}: wake-ups not counted here"
    discard (s.handle (.start 0 spec long))
    discard (s.handle (.write 0 (clip 480)))
    IO.sleep 300
    quiet "a stream that is not fed"
    discard (s.handle (.pause 0 true))
    discard (s.handle (.write 0 (clip 4800)))
    IO.sleep 50
    quiet "a held stream"
    discard (s.handle (.stop 0 false))
    IO.sleep 50
    quiet "no stream"
    discard (s.handle (.start 1 spec long))
    discard (s.handle (.write 1 (clip 48000)))
    discard (s.handle (.pause 1 true))
  let .ok () := r | require s!"idle: {match r with | .error e => e | _ => ""}" false
  require s!"idle: a held stream delayed the exit, {ms} ms" (ms < 4400)
  balanced "idle"

  -- Every native call that can fail: 0 new, 2 allocate, 3 enqueue, 4 start, 5 pause, 6 reset.
  fails "new" 0 1
  fails "allocate" 2 2
  fails "enqueue" 3 3
  fails "start" 4 1
  fails "pause" 5 1 fun s => discard (s.handle (.pause 0 true))
  fails "resume" 4 2 fun s => do
    discard (s.handle (.pause 0 true))
    discard (s.handle (.pause 0 false))
  fails "flush" 6 1 fun s => discard (s.handle (.flush 0))

  -- An exception in the body: it comes out, and what was queued is still played.
  let n ← count 0
  let (r, _, ms) ← session (α := Unit) fun s => do
    discard (s.handle (.start 0 spec long))
    discard (s.handle (.write 0 (clip 9600)))
    throw (.userError "planted")
  require "exception" (match r with | .error e => e == "planted" | _ => false)
  require s!"exception: {ms} ms" (ms < 1500)
  require "exception: the sound differs" (sound (← heard n.toUInt32) 0 == clip 9600)
  balanced "exception"

  -- A device that stands still delays the exit by the limit and no more.
  stall true
  let (r, _, ms) ← session fun s => do
    discard (s.handle (.start 0 spec long))
    discard (s.handle (.write 0 (clip 48000)))
  stall false
  require "stalled device" r.toOption.isSome
  require s!"stalled device: {ms} ms" (2900 ≤ ms && ms < 4500)
  balanced "stalled device"
  IO.println s!"  exit with a device that stands still: {ms} ms"

  -- A queue that cannot be disposed of is given up, once, and the log says so. Last: it stays.
  failCall 8 1
  let (r, log, _) ← session fun s => do
    discard (s.handle (.start 0 spec long))
    discard (s.handle (.stop 0 false))
  require s!"failed close: log {log}" (r.toOption.isSome && log.any (·.contains "sound queue close"))
  balanced "failed close" 1
  IO.println "macOS sound driver on the fake: clips, idle, faults, exception, exit OK"
