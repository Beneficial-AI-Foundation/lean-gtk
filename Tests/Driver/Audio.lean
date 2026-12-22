import LeanGtk.Driver.Audio
import LeanGtk.Test.Audio

/-! # The sound client of the end-to-end tests (Plan.md §4.15 M-7, M-8, M-10, M-11; §5.10)

`tests --sound-client` opens a session of the real driver (`Driver.Audio.withSession`) and does
what its standard input says, one command on each line; `scripts/test-audio.sh` runs it against
private servers and decides what is right. There is no suite here: `Tests/Driver/Sound.lean` has
the tests that need no server.

Every command is answered with one line. Where the driver answers with a `Status` that is
`STATE ACCEPTED DELIVERED QUEUED DROPPED UNDERRUNS [REASON]`, otherwise `ok`. What the driver logs
goes to standard error behind `log: `. The end of the input ends the session. Between commands the
main thread only waits for input, so whatever wakes the process up is the driver's doing.

* `load FILE`: the bytes that `write` takes its sound from;
* `start ID RATE CHANNELS u8|s16le LATENCY QUEUE dropNewest|dropOldest|flush` (nanoseconds);
* `write ID OFFSET SIZE`, `pause ID 0|1`, `flush ID`, `gain ID Q16`, `query ID`, `stop ID 0|1`;
* `conform RATE DIR`: the conformance script (M-11), see below.

**Conformance.** M-11 says: the same requests and the same demands of the device give the same
sound. A real server makes demands of its own, so the script's own schedule and its counters
cannot be compared. But the demands can be observed: the counter `delivered` before and after each
request tells how many frames the server took between two requests. `Track` gives the same requests
and these demands to the capture device, and requires the same counters after every request. What
is not observed is whether frames went just before or just after a request, so it keeps every order
that explains the counters (`splits`). The sound of the capture device goes to `DIR/ID-K.pcm`, one
file for each possible order; the script compares it with what the server got. -/

namespace Tests.Driver.Audio
open LeanGtk LeanGtk.Audio
open LeanGtk.Test.Audio (Outcome Script Cue)

/-- A status on one line. -/
private def line (s : Status) : String :=
  let (state, reason) := match s.state with
    | .closed => ("closed", "")
    | .starting => ("starting", "")
    | .playing => ("playing", "")
    | .paused => ("paused", "")
    | .failed r => ("failed", " " ++ r.replace "\n" " ")
  s!"{state} {s.accepted} {s.delivered} {s.queued} {s.dropped} {s.underruns}{reason}"

/-- One stream of the conformance script, on the capture device. -/
private structure Track where
  id : StreamId
  /-- What the driver had delivered when it was last asked. -/
  delivered : Nat := 0
  /-- The outcomes that explain all counters so far. -/
  outcomes : List (Outcome .default) := [{ rig := .start .default none (some 16777216) }]

/-- The device takes `n` frames. -/
private def want (id : StreamId) (n : Nat) (o : Outcome .default) : Option (Outcome .default) :=
  if n = 0 then some o else (LeanGtk.Test.Audio.cue .credit o 0 (.want id n)).toOption

/-- The same frames in the same places. The state and the underruns depend on the device. -/
private def agrees (id : StreamId) (s : Status) (o : Outcome .default) : Bool :=
  let r := o.status id
  r.accepted == s.accepted && r.delivered == s.delivered && r.queued == s.queued &&
    r.dropped == s.dropped

/-- The device took frames until the driver answered `s`; in between it did `request`, if any. -/
private def Track.follow (t : Track) (request : Option Request) (s : Status) : IO Track := do
  let taken := s.delivered - t.delivered
  let after (o : Outcome .default) : List (Outcome .default) := match request with
    | none => (want t.id taken o).toList
    | some r => (List.range (taken + 1)).filterMap fun k => do
        want t.id (taken - k) ((← want t.id k o).ask 0 r)
  let outcomes := (t.outcomes.flatMap after).filter (agrees t.id s)
  if outcomes.isEmpty then
    throw <| .userError s!"stream {t.id}: the capture device never gives the counters {line s}"
  if outcomes.length > 256 then throw <| .userError s!"stream {t.id}: too many possible orders"
  return { t with delivered := s.delivered, outcomes }

/-- The requests of the script. With a rate only those of stream 0 without the flush, as signed
16-bit mono at that rate, so that a pipe sink of the same format writes the sound unchanged. -/
private def requests (rate : Nat) : List (Nat × Request) :=
  if rate = 0 then Script.conformance.requests
  else Script.conformance.requests.filterMap fun (t, r) =>
    if r.id ≠ 0 then none else match r with
    | .start id _ cfg => some (t, .start id { rate, channels := .mono, format := .s16le } cfg)
    | .flush _ => none
    | r => some (t, r)

/-- Runs the script through the driver and follows it on the capture device. -/
private def conform (session : Driver.Audio.Session) (rate : Nat) (dir : System.FilePath) :
    IO Unit := do
  let ask (id : StreamId) : IO Status := do
    let some s ← session.handle (.query id) | throw <| .userError "no answer to a query"
    return s
  let mut tracks : List Track := []
  let start ← IO.monoNanosNow
  for (due, r) in requests rate do
    let passed := (← IO.monoNanosNow) - start
    if passed < due then IO.sleep ((due - passed + 999999) / 1000000).toUInt32
    let old := tracks.find? (·.id == r.id)
    let t ← match old with
      | some t => t.follow none (← ask r.id)
      | none => pure { id := r.id }
    discard <| session.handle r
    let t ← t.follow (some r) (← ask r.id)
    tracks := t :: tracks.filter (·.id != r.id)
  for t in tracks do
    let mut last ← ask t.id
    let mut patience := 1000
    while last.queued > 0 && patience > 0 do
      IO.sleep 10
      last ← ask t.id
      patience := patience - 1
    if last.queued > 0 || last.state != .closed then
      throw <| .userError s!"stream {t.id} did not end within 10 s: {line last}"
    let t ← t.follow none last
    let sounds ← t.outcomes.mapM fun o =>
      if (o.tracksOf t.id).isEmpty then pure ByteArray.empty else match o.pcm t.id with
      | .ok p => pure p.bytes
      | .error e => throw <| .userError (toString e)
    for (b, k) in sounds.eraseDups.zipIdx do
      IO.FS.writeBinFile (dir / s!"{t.id}-{k}.pcm") b

/-- One command. -/
private def command (session : Driver.Audio.Session) (sound : IO.Ref ByteArray)
    (words : List String) : IO String := do
  let ask (r : Request) : IO String := return ((← session.handle r).map line).getD "ok"
  let bad : IO String := throw <| .userError s!"bad command: {words}"
  match words with
  | ["load", file] => sound.set (← IO.FS.readBinFile file); return "ok"
  | ["conform", rate, dir] =>
    let some rate := rate.toNat? | bad
    conform session rate dir
    return "ok"
  | ["start", id, rate, channels, format, latency, queue, overflow] =>
    let [some id, some rate, some latency, some maxQueue] :=
      [id, rate, latency, queue].map (·.toNat?) | bad
    let some channels := [("1", Channels.mono), ("2", .stereo)].lookup channels | bad
    let some format := [("u8", SampleFormat.u8), ("s16le", .s16le)].lookup format | bad
    let some overflow :=
      [("dropNewest", Overflow.dropNewest), ("dropOldest", .dropOldest), ("flush", .flush)].lookup
        overflow | bad
    ask (.start id { rate, channels, format } { latency, maxQueue, overflow })
  | name :: args =>
    match name, args.map (·.toNat?) with
    | "write", [some id, some start, some size] =>
      ask (.write id ((← sound.get).extract start (start + size)))
    | "pause", [some id, some on] => ask (.pause id (on != 0))
    | "flush", [some id] => ask (.flush id)
    | "gain", [some id, some q16] => ask (.gain id q16)
    | "query", [some id] => ask (.query id)
    | "stop", [some id, some drain] => ask (.stop id (drain != 0))
    | _, _ => bad
  | [] => bad

/-- `tests --sound-client`: see the module doc. -/
def client : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let sound ← IO.mkRef ByteArray.empty
  Driver.Audio.withSession
      { applicationName := "lean-gtk tests", log := fun s => IO.eprintln s!"log: {s}" }
      fun session => do
    repeat
      let text ← input.getLine
      if text.isEmpty then break
      output.putStrLn (← command session sound (text.trimAscii.toString.splitOn " "))
      output.flush
  return 0

end Tests.Driver.Audio
