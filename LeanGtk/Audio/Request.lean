import LeanGtk.Audio.Queue

/-!
# Sound requests and their answers (Plan.md §5.10, §4.15 M-5, M-9)

What an app says to the sound session and what it hears back, as plain values:

* `Request` is the closed set of things an app can ask for. An app carries it in its own
  effect type through `Cmd.app`. No constructor records, loads anything, or touches another
  program's sound (M-9).
* `StreamConfig` gives the latency target, the cap of the local queue and the overflow
  policy of a stream. Its durations are `Nat` nanoseconds: `LeanGtk.Duration` is the same
  type, but lives in a higher layer.
* `Status` is the answer to `start`, `query` and `stop`: the state of the stream and its
  frame counters, with `accepted = delivered + queued + dropped` (M-5).

The values are checked where they are used: `Audio.Stream.create` checks the format and the
configuration, `Audio.Stream.write` the bytes.
-/

namespace LeanGtk.Audio

/-- The app's own name for a stream (Plan.md §5.10). -/
abbrev StreamId := Nat

/-- How a stream is buffered (Plan.md §5.10). Durations are nanoseconds. -/
structure StreamConfig where
  /-- The latency target of the device's buffer: 80 ms. -/
  latency : Nat := 80000000
  /-- The most sound the stream's own queue holds: 250 ms. -/
  maxQueue : Nat := 250000000
  /-- What happens to a write that would exceed `maxQueue`. -/
  overflow : Overflow := .flush
  deriving DecidableEq, Repr

/-- The default configuration (`{}`), not the all-zero one. -/
instance : Inhabited StreamConfig := ⟨{}⟩

/-- Everything an app can ask of the sound session (Plan.md §5.10). The set is closed, and
nothing in it records (M-9). -/
inductive Request where
  /-- Open a stream for frames of the format `spec`. Answered with a `Status`. -/
  | start (id : StreamId) (spec : Spec) (cfg : StreamConfig := {})
  /-- Queue interleaved bytes, a whole number of frames of the stream's format. -/
  | write (id : StreamId) (pcm : ByteArray)
  /-- Hold the stream (`true`) or let it go on (`false`). What is queued stays queued. -/
  | pause (id : StreamId) (paused : Bool)
  /-- Drop what is queued. -/
  | flush (id : StreamId)
  /-- Set the gain in units of 1/65536; 65536 is unity. -/
  | gain (id : StreamId) (q16 : Nat)
  /-- Ask for the `Status`. -/
  | query (id : StreamId)
  /-- End the stream: after playing what is queued (`drain = true`), or at once. Answered
  with a `Status`. -/
  | stop (id : StreamId) (drain : Bool := true)
  deriving DecidableEq

/-- The stream a request is about. -/
def Request.id : Request → StreamId
  | .start id _ _ | .write id _ | .pause id _ | .flush id | .gain id _ | .query id
  | .stop id _ => id

/-- Where a stream is in its life (Plan.md §5.10). -/
inductive StreamState where
  /-- Not open: never started, stopped, or drained. -/
  | closed
  /-- Open, but the device has not started yet. -/
  | starting
  /-- The device takes frames. A stream that drains is still playing. -/
  | playing
  /-- Held by the app. -/
  | paused
  /-- The device failed for this reason. The stream goes on against a silent device. -/
  | failed (reason : String)
  deriving DecidableEq, Repr, Inhabited

/-- The answer to `start`, `query` and `stop` (Plan.md §5.10). The counters are in frames
since the stream was opened, except `underruns`, which counts events. For the status of a
stream, `accepted = delivered + queued + dropped` (M-5). The default is the status of a
stream that was never opened. -/
structure Status where
  /-- The state of the stream. -/
  state : StreamState := .closed
  /-- Frames taken from the app, including those dropped later. -/
  accepted : Nat := 0
  /-- Frames handed to the device; silence put in for missing frames is not counted. -/
  delivered : Nat := 0
  /-- Frames waiting now. -/
  queued : Nat := 0
  /-- Frames lost, by overflow, by `flush` or by a stop without a drain. -/
  dropped : Nat := 0
  /-- Times the device ran out of sound while the app was expected to supply it. -/
  underruns : Nat := 0
  deriving DecidableEq, Repr, Inhabited

end LeanGtk.Audio
