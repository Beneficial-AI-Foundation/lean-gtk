import LeanGtk.Audio.Session
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Sound session suite (task 20.8b; Plan.md §4.15 M-5, M-10, §5.10)

Random requests and device events for several streams, run on the session and on a model
written here: a plain list of streams of numbers, with its own rules for names, room, faults
and actions. Answers, bytes, actions and the whole state are compared after every step. Then
fixed scripts: the emulator of Plan.md §5.10, every bad request, the stream limit, ends and
restarts, failures and rest. The properties are proved in
`LeanGtk/Proofs/Stability/AudioSession.lean`; these tests run the compiled code.
-/

namespace Tests.Audio.Session

open LeanGtk LeanGtk.Audio Tests.Kit

/-- Room for three streams, so that tests reach the limit. -/
def lim : Limits := { Limits.default with audioStreams := 3 }

/-- Mono, unsigned 8-bit, 8 000 Hz: a frame is one byte and lasts 125 000 ns. -/
def mono : Audio.Spec := { rate := 8000, channels := .mono, format := .u8 }

/-- A cap of six frames, a latency target of two. -/
def config : StreamConfig := { latency := 250000, maxQueue := 750000 }

/-- Bytes from numbers. -/
def raw (xs : List Nat) : ByteArray := (xs.map UInt8.ofNat).toByteArray

/-! ## The model -/

/-- A stream of the model. -/
structure MStream where
  /-- Names. -/
  id : Nat
  /-- The device's name. -/
  key : Nat
  /-- Bytes queued, oldest first. -/
  queued : List UInt8 := []
  /-- Counters: accepted, delivered, dropped, underruns. -/
  acc : Nat := 0
  /-- Delivered. -/
  del : Nat := 0
  /-- Dropped. -/
  dro : Nat := 0
  /-- Underruns. -/
  und : Nat := 0
  /-- Held. -/
  paused : Bool := false
  /-- A device is there. -/
  started : Bool := false
  /-- Written to since the last flush. -/
  primed : Bool := false
  /-- The gap the stream is in was counted: no frame was written since. -/
  counted : Bool := false
  /-- Stopped by the app. -/
  stopped : Bool := false
  /-- Ended. -/
  closed : Bool := false
  /-- The first failure of the device. -/
  failure : Option String := none
  /-- The first refused write not reported. -/
  fault : Option String := none

/-- The model of a session. -/
structure Model where
  /-- The streams, oldest first. -/
  streams : List MStream := []
  /-- Ended, but maybe still on the device. -/
  leaving : List Nat := []
  /-- The next key. -/
  next : Nat := 0
  /-- Why the device is gone. -/
  lost : Option String := none

/-- What a model step gives: answer, bytes, actions. -/
abbrev Out := Option Status × List UInt8 × List Action

/-- Frames may move. -/
def MStream.serving (m : MStream) : Bool := m.started && !m.paused && !m.closed

/-- The status without the fault. -/
def MStream.status (m : MStream) : Status where
  state :=
    if m.closed then .closed
    else match m.failure with
      | some r => .failed r
      | none => if m.paused then .paused else if m.started then .playing else .starting
  accepted := m.acc
  delivered := m.del
  queued := m.queued.length
  dropped := m.dro
  underruns := m.und

/-- The status for the app. -/
def MStream.report (m : MStream) : Status :=
  match m.fault with
  | some r => { m.status with state := .failed r }
  | none => m.status

/-- The announcement of frames. -/
def MStream.ready (m : MStream) : List Action :=
  if m.serving && !m.queued.isEmpty then [.ready m.key] else []

/-- A stream described to a device. -/
def MStream.describe (m : MStream) : List Action :=
  [.open m.key m.id mono 2 6] ++ (if m.paused then [.cork m.key true] else []) ++ m.ready

/-- Put a stream back; a stream that ends starts to leave. -/
def Model.put (s : Model) (old new : MStream) : Model :=
  { s with
    streams := s.streams.map fun m => if m.key == old.key then new else m
    leaving := if new.closed && !old.closed then s.leaving ++ [old.key] else s.leaving }

/-- Drop the queue. -/
def MStream.clear (m : MStream) : MStream :=
  { m with queued := [], dro := m.dro + m.queued.length }

/-- The failure of one stream's device. -/
def MStream.fail (m : MStream) (r : String) : MStream × List Action :=
  if m.closed then (m, [])
  else
    let m := { m with started := true, failure := some (m.failure.getD r) }
    (m, m.describe)

/-- Remove the oldest ended stream. -/
def dropEnded : List MStream → List MStream
  | [] => []
  | m :: ms => if m.closed then ms else m :: dropEnded ms

/-- Requests on the model. -/
def Model.request (s : Model) : Request → Model × Out
  | .start id spec cfg =>
    let running := s.streams.any fun m => m.id == id && !m.closed
    let held := (s.streams.filter fun m => !m.closed).length + s.leaving.length
    let no := fun (r : String) => (s, (some { state := .failed r }, [], []))
    if running then no "invalid argument: sound stream id is in use"
    else if held ≥ 3 then
      no s!"limit exceeded: sound streams is {held + 1}, limit 3"
    else if spec.rate < 8000 then no (toString (Audio.Spec.rateTooLow spec.rate))
    else if cfg.maxQueue < 125000 then no "invalid argument: sound queue cap is 0 frames"
    else
      let others := s.streams.filter (·.id != id)
      let others := if others.length ≥ 3 then dropEnded others else others
      let m : MStream := { id, key := s.next, started := s.lost.isSome, failure := s.lost }
      ({ s with streams := others ++ [m], next := s.next + 1 }, (some m.status, [], m.describe))
  | r =>
    match s.streams.find? (·.id == r.id) with
    | none => (s, (match r with | .query _ | .stop _ _ => some {} | _ => none, [], []))
    | some m =>
      match r with
      | .write _ b =>
        if m.stopped then
          (s.put m { m with fault := some (m.fault.getD
            "invalid argument: write to a sound stream that was stopped") }, (none, [], []))
        else
          let all := m.queued ++ b.toList
          let kept := if all.length ≤ 6 then all else b.toList.drop (b.size - 6)
          let new := { m with
            queued := kept, acc := m.acc + b.size, dro := m.dro + (all.length - kept.length)
            primed := m.primed || b.size != 0
            counted := m.counted && b.size == 0 }
          (s.put m new, (none, [], new.ready))
      | .pause _ p =>
        let new := { m with paused := p }
        (s.put m new,
          (none, [], if m.closed || m.paused == p then [] else .cork m.key p :: new.ready))
      | .flush _ =>
        let new := { m.clear with primed := false, closed := m.closed || m.stopped }
        (s.put m new, (none, [],
          if m.closed then [] else if m.stopped then [.close m.key] else [.flush m.key]))
      | .gain _ _ => (s, (none, [], []))
      | .query _ => (s.put m { m with fault := none }, (some m.report, [], []))
      | .stop _ drain =>
        if m.closed then
          (s.put m { m with fault := none }, (some m.report, [],
            if !drain && s.leaving.contains m.key then [.close m.key] else []))
        else if drain && !m.queued.isEmpty then
          let new := { m with stopped := true, fault := none }
          (s.put m new, (some { new with fault := m.fault }.report, [], []))
        else
          let new := { m.clear with stopped := true, closed := true, fault := none }
          (s.put m new, (some { new with fault := m.fault }.report, [],
            [if drain && !m.paused then .drain m.key else .close m.key]))
      | .start _ _ _ => (s, (none, [], []))

/-- Hand out up to `n` bytes. -/
def Model.deliver (s : Model) (m : MStream) (n : Nat) : Model × List UInt8 × List Action :=
  if m.serving then
    let out := m.queued.take n
    let left := m.queued.drop n
    let ends := m.stopped && left.isEmpty
    (s.put m { m with queued := left, del := m.del + out.length, closed := ends },
      out, if ends then [.drain m.key] else [])
  else (s, [], [])

/-- Device events on the model. -/
def Model.event (s : Model) (ev : Event) : Model × Out :=
  match ev with
  | .lost r =>
    let both := s.streams.map (·.fail r)
    ({ s with streams := both.map (·.1), leaving := [], lost := some (s.lost.getD r) },
      (none, [], both.flatMap (·.2)))
  | _ =>
    let k := ev.key?.getD 0
    let s := match ev with
      | .failed _ _ | .closed _ => { s with leaving := s.leaving.filter (· != k) }
      | _ => s
    match s.streams.find? (·.key == k) with
    | none => (s, (none, [], []))
    | some m =>
      let expects := m.serving && !m.stopped && m.primed
      match ev with
      | .started _ =>
        let new := { m with started := true }
        (s.put m new, (none, [], new.ready))
      | .failed _ r => let (new, a) := m.fail r; (s.put m new, (none, [], a))
      | .closed _ =>
        let (new, a) := m.fail "the sound device closed the stream"
        (s.put m new, (none, [], a))
      | .underflow _ =>
        (s.put m { m with
          und := m.und + (if expects then 1 else 0)
          counted := m.counted || (expects && m.queued.isEmpty) }, (none, [], []))
      | .take _ c => let (s, out, a) := s.deliver m c; (s, (none, out, a))
      | .demand _ n =>
        let short := expects && !m.counted && m.queued.length < n
        let m' := { m with
          und := m.und + (if short then 1 else 0), counted := m.counted || short }
        let (s, out, a) := (s.put m m').deliver m' n
        (s, (none, out ++ List.replicate (n - out.length) 128, a))
      | .lost _ => (s, (none, [], []))

/-- Does the session agree with the model? -/
def agrees (s : Session lim) (m : Model) : Bool :=
  s.entries.length == m.streams.length &&
    (s.entries.zip m.streams).all (fun (e, x) =>
      e.id == x.id && e.key == x.key && e.stream.status == x.status && e.fault == x.fault &&
        e.stream.contents.flatten == x.queued && e.stream.isClosed == x.closed) &&
    s.leaving == m.leaving && s.nextKey == m.next && s.lost == m.lost &&
    s.deviceStreams ≤ 3 && s.entries.length ≤ 3 &&
    s.waiting == (m.streams.filter fun x => x.serving && !x.queued.isEmpty).map (·.key) &&
    s.needsClock == (m.streams.any fun x =>
      x.serving && (!x.queued.isEmpty || (!x.stopped && x.primed))) &&
    s.needsTick == m.streams.any fun x =>
      x.serving && (!x.queued.isEmpty || (!x.stopped && x.primed && !x.counted))

/-- An input from three numbers, for a session with these keys. -/
def inputOf (keys : List Nat) (next : Nat) : Nat × Nat × Nat → Input
  | (kind, who, n) =>
    let key := if who = 4 then n % (next + 1) else keys.getD (who % (keys.length + 1)) next
    match kind with
    | 0 | 1 => .request (.start who mono config)
    | 2 =>
      if n % 2 = 0 then .request (.start who { mono with rate := 7999 } config)
      else .request (.start who mono { config with maxQueue := 124999 })
    | 3 | 4 | 5 | 6 =>
      .request (.write who (raw ((List.range n).map fun i => 16 * who + i + kind)))
    | 7 | 8 => .request (.pause who (n % 2 = 0))
    | 9 => .request (.flush who)
    | 10 => .request (.query who)
    | 11 | 12 => .request (.stop who (n % 3 != 0))
    | 13 | 14 => .device (.started key)
    | 15 => .device (if n = 0 then .lost "gone" else .failed key s!"reason {n}")
    | 16 => .device (.underflow key)
    | 17 | 18 => .device (.closed (if n < 6 then keys.getD 0 key else key))
    | 19 | 20 => .device (.take key n)
    | _ => .device (.demand key n)

/-- Run raw inputs on both; `false` at the first disagreement. -/
def runBoth : Session lim → Model → List (Nat × Nat × Nat) → Bool
  | s, m, [] => agrees s m
  | s, m, op :: ops =>
    -- Leaving keys first, so that many `closed` events are about one of them.
    let i := inputOf (m.leaving ++ m.streams.map (·.key)) m.next op
    let r := s.step i
    let (m', answer, bytes, actions) := match i with
      | .request r => m.request r
      | .device ev => m.event ev
    agrees s m && r.answer == answer && r.actions == actions &&
      (r.pcm.map (·.bytes.toList)).getD [] == bytes && runBoth r.session m' ops

/-- Property checks. -/
def props (trials : Nat := 500) : IO Nat := do
  let op := fun kinds => Gen.pair (Gen.nat kinds) (Gen.pair (Gen.nat 4) (Gen.nat 8))
  let a ← check "every history of a session agrees with the model" (Gen.listOf 60 (op 22))
    (runBoth (Audio.Session.empty lim) {}) (trials := trials)
  -- Three streams run from the start.
  let b ← check "and with three running streams"
    (Gen.listOf 40 (op 22))
    (fun ops => runBoth (Audio.Session.empty lim) {}
      ([(0, 0, 0), (0, 1, 0), (0, 2, 0), (13, 0, 0), (13, 1, 0), (13, 2, 0)] ++ ops))
    (trials := trials)
  return a + b

/-! ## Scripts -/

/-- Run requests and events; the session, and for each input that gave some its answer (state
and the counters accepted, delivered, queued, dropped, underruns), bytes and actions. -/
def script (s : Session lim) (is : List Input) :
    Session lim × List (Option (StreamState × List Nat)) × List (List Nat) × List Action :=
  let (s, as, bs, acts) := is.foldl (init := (s, #[], #[], #[]))
    fun (s, as, bs, acts) i =>
      let r := s.step i
      (r.session, as.push (r.answer.map fun a =>
          (a.state, [a.accepted, a.delivered, a.queued, a.dropped, a.underruns])),
        (match r.pcm with
          | some p => bs.push (p.bytes.toList.map UInt8.toNat)
          | none => bs), acts ++ r.actions.toArray)
  (s, as.toList.filter Option.isSome, bs.toList, acts.toList)

/-- A request as an input. -/
def ask (r : Request) : Input := .request r

/-- An event as an input. -/
def dev (e : Event) : Input := .device e

/-- A session with nothing in it. -/
def new : Session lim := Audio.Session.empty lim

/-- Start stream `id` and its device, under the key `key`. -/
def begin (id key : Nat) : List Input := [ask (.start id mono config), dev (.started key)]

/-- The emulator of Plan.md §5.10: start, a write per frame, a query, stop. -/
def emulator : IO Nat := do
  let mut fails := 0
  let frame := fun (n : Nat) => [ask (.write 0 (raw [n, n + 1])), dev (.take 0 2)]
  let (s, as, bs, acts) := script new
    (begin 0 0 ++ frame 1 ++ frame 3 ++ [ask (.query 0), ask (.write 0 (raw [5, 6, 7])),
      ask (.stop 0), dev (.take 0 2), ask (.query 0), dev (.take 0 9), ask (.query 0),
      dev (.closed 0), ask (.query 0)])
  fails := fails + (← expect "emulator: the answers"
    (as == [some (.starting, [0, 0, 0, 0, 0]), some (.playing, [4, 4, 0, 0, 0]),
      some (.playing, [7, 4, 3, 0, 0]), some (.playing, [7, 6, 1, 0, 0]),
      some (.closed, [7, 7, 0, 0, 0]), some (.closed, [7, 7, 0, 0, 0])]))
  fails := fails + (← expect "emulator: the bytes" (bs == [[1, 2], [3, 4], [5, 6], [7]]))
  fails := fails + (← expect "emulator: the actions"
    (acts == [.open 0 0 mono 2 6, .ready 0, .ready 0, .ready 0, .drain 0]))
  fails := fails + (← expect "emulator: at the end nothing is held, the entry remains"
    (s.deviceStreams == 0 && s.entries.length == 1 && !s.needsClock && s.resting))
  -- The default limits and configuration, with a device of another format.
  let r := (Audio.Session.empty Limits.default (some {})).handle
    (.start 0 { rate := 44100, channels := .mono })
  fails := fails + (← expect "the device gets its own format"
    (r.actions == [.open 0 0 { rate := 44100 } 3528 11025]))
  return fails

/-- Every bad request. -/
def bad : IO Nat := do
  let mut fails := 0
  let failed := fun (r : String) => some (StreamState.failed r, [0, 0, 0, 0, 0])
  -- Unknown ids.
  let (s, as, _, acts) := script new [ask (.write 5 (raw [1])), ask (.pause 5 true),
    ask (.flush 5), ask (.gain 5 1), ask (.query 5), ask (.stop 5)]
  fails := fails + (← expect "an unknown id: closed, nothing accepted, nothing to do"
    (as == [some (.closed, [0, 0, 0, 0, 0]), some (.closed, [0, 0, 0, 0, 0])] &&
      acts.isEmpty && s.entries.isEmpty &&
      (new.handle (.write 5 (raw [1]))).log == some Audio.Session.unknown))
  -- Starts.
  let (s, as, _, acts) := script new (begin 1 0 ++ [ask (.write 1 (raw [1, 2])),
    ask (.start 1 mono config), ask (.query 1)])
  fails := fails + (← expect "a start of an id in use is refused, the stream goes on"
    (as.drop 1 == [failed "invalid argument: sound stream id is in use",
      some (.playing, [2, 0, 2, 0, 0])] && acts == [.open 0 1 mono 2 6, .ready 0] &&
      s.nextKey == 1))
  let (s, as, _, acts) := script new [ask (.start 0 { mono with rate := 1 } config),
    ask (.start 0 mono { config with maxQueue := 0 }), ask (.query 0)]
  fails := fails + (← expect "a bad format or configuration is refused"
    (as == [failed (toString (Audio.Spec.rateTooLow 1)),
      failed "invalid argument: sound queue cap is 0 frames",
      some (.closed, [0, 0, 0, 0, 0])] && acts.isEmpty && s.entries.isEmpty))
  -- Writes: the first reason is reported once.
  let stereo : Audio.Spec := { rate := 8000 }
  let tooLong := ByteArray.mk (Array.replicate (lim.audioWrite + 1) 0)
  let (s, as, _, acts) := script new [ask (.start 0 stereo config),
    ask (.write 0 (raw [1, 2, 3, 4])), ask (.write 0 (raw [1, 2, 3])), ask (.write 0 tooLong),
    ask (.query 0), ask (.query 0), ask (.write 0 tooLong), ask (.query 0)]
  fails := fails + (← expect "partial and oversized writes are reported once, the first first"
    (as.drop 1 == [
      some (.failed (toString (Pcm.partialFrame stereo 3)), [1, 0, 1, 0, 0]),
      some (.starting, [1, 0, 1, 0, 0]),
      some (.failed (toString (Error.limitExceeded .audioWrite (lim.audioWrite + 1)
        lim.audioWrite)), [1, 0, 1, 0, 0])] && acts.length == 1 && s.entries.length == 1))
  let late := toString Audio.Stream.stopped
  let (_, as, _, _) := script new (begin 0 0 ++ [ask (.write 0 (raw [1])), ask (.stop 0),
    ask (.write 0 (raw [2])), dev (.take 0 5), ask (.query 0), ask (.query 0)])
  fails := fails + (← expect "a write after stop is reported once"
    (as.drop 2 == [some (.failed late, [1, 1, 0, 0, 0]), some (.closed, [1, 1, 0, 0, 0])]))
  let (_, as, _, _) := script new (begin 0 0 ++ [ask (.stop 0), ask (.write 0 (raw [2])),
    ask (.stop 0), ask (.stop 0)])
  fails := fails + (← expect "the answer to a stop reports it too"
    (as.drop 2 == [some (.failed late, [0, 0, 0, 0, 0]), some (.closed, [0, 0, 0, 0, 0])]))
  let r := (script new (begin 0 0)).1.event (.demand 0 (lim.audioQueue + 1))
  fails := fails + (← expect "a demand above the limit is an error for the log"
    (r.pcm.isNone && r.log ==
      some (.limitExceeded .audioQueue (lim.audioQueue + 1) lim.audioQueue)))
  return fails

/-- The limit, ends and restarts. -/
def ends : IO Nat := do
  let mut fails := 0
  let full := "limit exceeded: sound streams is 4, limit 3"
  let three := (script new (begin 0 0 ++ begin 1 1 ++ begin 2 2)).1
  let (s, as, _, acts) := script three [ask (.start 3 mono config), ask (.stop 1 false),
    ask (.start 3 mono config), dev (.closed 1), ask (.start 3 mono config), ask (.query 1)]
  fails := fails + (← expect "a fourth stream waits until the device has let one go"
    (as == [some (.failed full, [0, 0, 0, 0, 0]), some (.closed, [0, 0, 0, 0, 0]),
      some (.failed full, [0, 0, 0, 0, 0]), some (.starting, [0, 0, 0, 0, 0]),
      some (.closed, [0, 0, 0, 0, 0])] && acts == [.close 1, .open 3 3 mono 2 6] &&
      s.entries.map (·.id) == [0, 2, 3] && s.deviceStreams == 3))
  -- Restart at once: late events of the old stream do not reach the new one.
  let (s, as, bs, acts) := script new (begin 0 0 ++ [ask (.write 0 (raw [1, 2])),
    ask (.stop 0 false), ask (.start 0 mono config), ask (.write 0 (raw [9])),
    dev (.take 0 5), dev (.failed 0 "late"), dev (.started 1), dev (.take 1 5),
    ask (.query 0)])
  fails := fails + (← expect "an id may be started again at once, under a new key"
    (as.drop 1 == [some (.closed, [2, 0, 0, 2, 0]), some (.starting, [0, 0, 0, 0, 0]),
      some (.playing, [1, 1, 0, 0, 0])] && bs == [[9]] && s.leaving.isEmpty &&
      acts == [.open 0 0 mono 2 6, .ready 0, .close 0, .open 1 0 mono 2 6, .ready 1]))
  let (_, _, _, acts) := script new (begin 0 0 ++ [ask (.pause 0 true), ask (.pause 0 true),
    ask (.stop 0), ask (.stop 0 false), dev (.closed 0), ask (.stop 0 false)])
  fails := fails + (← expect "a drain of a held empty stream closes it"
    (acts == [.open 0 0 mono 2 6, .cork 0 true, .close 0, .close 0]))
  let (_, _, _, acts) := script new (begin 0 0 ++ [ask (.write 0 (raw [1])), ask (.flush 0),
    ask (.write 0 (raw [1])), ask (.stop 0), ask (.flush 0)])
  fails := fails + (← expect "a flush reaches the device; during a drain it closes the stream"
    (acts == [.open 0 0 mono 2 6, .ready 0, .flush 0, .ready 0, .close 0]))
  return fails

/-- Failures and rest. -/
def failures : IO Nat := do
  let mut fails := 0
  let (s, as, bs, acts) := script new (begin 0 0 ++ begin 1 1 ++ [ask (.write 0 (raw [1, 2])),
    ask (.pause 1 true), dev (.failed 0 "killed"), dev (.lost "no server"), dev (.demand 0 3),
    ask (.query 0), ask (.query 1), ask (.start 2 mono config), ask (.write 2 (raw [7])),
    dev (.take 2 1)])
  fails := fails + (← expect "failed streams go on, new ones say why"
    (as.drop 2 == [some (.failed "killed", [2, 2, 0, 0, 1]),
      some (.failed "no server", [0, 0, 0, 0, 0]), some (.failed "no server", [0, 0, 0, 0, 0])]
      && bs == [[1, 2, 128], [7]] && s.lost == some "no server"))
  fails := fails + (← expect "the silent device hears of every stream"
    (acts.drop 4 == [.open 0 0 mono 2 6, .ready 0, .open 0 0 mono 2 6, .ready 0,
      .open 1 1 mono 2 6, .cork 1 true, .open 2 2 mono 2 6, .ready 2]))
  let (s, as, _, _) := script new (begin 0 0 ++ [dev (.closed 0), ask (.query 0)])
  fails := fails + (← expect "a stream the device closed by itself has failed"
    (as.drop 1 == [some (.failed Audio.Session.closedByDevice, [0, 0, 0, 0, 0])] &&
      s.deviceStreams == 1))
  -- Rest.
  let busy := (script new (begin 0 0 ++ begin 1 1 ++ [ask (.write 0 (raw [1])),
    ask (.write 1 (raw [2]))])).1
  let held := (script busy [ask (.pause 0 true), ask (.stop 1), dev (.take 1 9)]).1
  let (after, _, bs, acts) := script held [dev (.take 0 9), dev (.take 1 9), dev (.demand 0 2),
    dev (.started 0), dev (.underflow 0)]
  fails := fails + (← expect "paused or drained streams ask for nothing"
    (busy.waiting == [0, 1] && busy.needsClock && !busy.resting && !new.needsClock &&
      held.resting && held.waiting.isEmpty && !held.needsClock &&
      bs == [[], [], [128, 128]] && acts.isEmpty && !after.needsClock))
  fails := fails + (← expect "a resumed stream is ready again"
    ((script held [ask (.pause 0 false)]).2.2.2 == [.cork 0 false, .ready 0]))
  return fails

/-- The sound session suite. -/
def suite : Suite where
  name := "audio.session"
  run := do
    return (← props) + (← emulator) + (← bad) + (← ends) + (← failures)

end Tests.Audio.Session
