import LeanGtk.Backend.Audio.Null
import LeanGtk.Core.Bytes.Reader

/-!
# The macOS sound device, pure side (Plan.md §4.15 M-7, M-8, M-9, M-10, §5.10)

The machine between `Audio.Session` and the AudioToolbox shim (`c/macos/lgtk_audio.h`;
`c/win/lgtk_wasapi.h` has the same contract, so all of this holds on Windows too;
`docs/sound-plan.md` §8). Native code has one ring buffer for each stream and a callback that
empties it on AudioToolbox's thread; everything that is a decision is here.

**One step.** `State.step` takes an `Input`, a request of the app, the reply to a `Command`,
or "time advances by `d` nanoseconds", and gives the new state and the commands to carry out,
in order. The replies are inputs again. `carry` runs this to its end over any monad; three
rounds are always enough, because the reply to a `status` leads to at most a `write` or a
`close`, any other reply to at most a `close`, and `close` has no reply.

| session action | commands |
|---|---|
| `open` | `open`, answered to the session with `started` or `failed` |
| `cork` | `pause` |
| `flush` | `flush` |
| `ready` | none; the stream is looked at in the next `advance`, also one by 0 |
| `drain` | none; the stream is looked at until the device has finished, then `close` |
| `close` | `close`; the session hears `closed` at once, since the call is synchronous |

**Writing.** Frames leave the session only after a look at the status, and never more than the
room it reports. The ring takes them all, or the stream has failed. So a gain, a pause or a
flush acts on everything that is not yet in the ring.

**When to look.** The callback cannot wake Lean. `State.nextTick` is the time until the first
stream has to be looked at: when half of its ring is played while more frames are queued, when
the ring runs dry while the app is expected to write, and when a drain should be over; never
sooner than `pollFloor` after the last look, except when there is something new to do. It is
`none` when nothing plays (M-10): also for a stream that is open and simply has no sound.
Underruns are counted by the callback and reach the session at the next look; several between
two looks count as one.

**Untrusted status.** `Report.decode` accepts exactly 64 bytes and checks every field;
`Line.accepts` compares with what was written and with the report before. Nonsense, a counter
that goes backwards, or an error of AudioToolbox fails the stream.

**Failure is silence** (`docs/sound-plan.md` §4.6), one stream at a time: a stream that fails
is closed natively and goes on against a line of the null device, which is part of the state.
A device that never finishes a drain is given up after `maxStalls` looks without progress.
-/

namespace LeanGtk.Audio.Mac

open Bytes

/-! ## The status -/

/-- The most frames a ring may have; `LGTK_AUDIO_MAX_RING`. -/
def maxRing : Nat := 1048576

/-- The most frames in one buffer of the device; `LGTK_AUDIO_MAX_PERIOD`. -/
def maxPeriod : Nat := 65536

/-- The greatest position or count believed: 2⁶² − 1, 700 thousand years at 192 kHz. -/
@[noinline] def maxCount : Nat := 4611686018427387903

/-- What the shim says about one stream (`lgtk_audio_status_t`). Positions count frames since
the stream was opened. -/
structure Report where
  /-- The device is held. -/
  paused : Bool
  /-- The frames the ring holds. -/
  capacity : Nat
  /-- The `OSStatus` of macOS or the `HRESULT` of Windows, or 0. -/
  error : Int
  /-- Frames written to the ring. -/
  written : Nat
  /-- Frames that have left the ring. -/
  taken : Nat
  /-- Frames before this position were flushed or taken. -/
  flushed : Nat
  /-- Frames before this position are played or thrown away. -/
  finished : Nat
  /-- How often sound was missing. -/
  underruns : Nat
  /-- Frames of silence that filled gaps. -/
  silence : Nat
  deriving DecidableEq, Repr

namespace Report

/-- What holds of every report that makes sense. -/
structure Valid (r : Report) : Prop where
  /-- There is a ring. -/
  capacity_pos : 0 < r.capacity
  /-- The ring is bounded. -/
  capacity_le : r.capacity ≤ maxRing
  /-- Only what was taken can be finished. -/
  finished_le : r.finished ≤ r.taken
  /-- Only what was written can be taken. -/
  taken_le : r.taken ≤ r.written
  /-- Only what was written can be flushed. -/
  flushed_le : r.flushed ≤ r.written
  /-- The ring holds no more than its capacity. -/
  fits : r.written - r.taken ≤ r.capacity
  /-- Positions are bounded. -/
  written_le : r.written ≤ maxCount
  /-- Counts are bounded. -/
  underruns_le : r.underruns ≤ maxCount
  /-- Counts are bounded. -/
  silence_le : r.silence ≤ maxCount

instance (r : Report) : Decidable r.Valid :=
  decidable_of_iff (0 < r.capacity ∧ r.capacity ≤ maxRing ∧ r.finished ≤ r.taken ∧
      r.taken ≤ r.written ∧ r.flushed ≤ r.written ∧ r.written - r.taken ≤ r.capacity ∧
      r.written ≤ maxCount ∧ r.underruns ≤ maxCount ∧ r.silence ≤ maxCount)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩,
      fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

/-- The frames the ring has room for. -/
def room (r : Report) : Nat := r.capacity - (r.written - r.taken)

/-- The frames in the ring that will be played. -/
def level (r : Report) : Nat := r.written - max r.taken r.flushed

/-- The size of a status: `sizeof(lgtk_audio_status_t)`. -/
def size : Nat := 64

private def bad (pos : Nat) (what : String) : Error := .malformed "AudioQueue status" pos what

private def word (r : Reader) : Result (Nat × Reader) := do
  let (lo, r) ← r.u32le
  let (hi, r) ← r.u32le
  return (lo.toNat + hi.toNat <<< 32, r)

private def parse (b : ByteArray) : Result Report := do
  let r := Reader.ofBytes b "AudioQueue status"
  let (version, r) ← r.u32le
  let (flags, r) ← r.u32le
  let (capacity, r) ← r.u32le
  let (error, r) ← r.i32le
  let (written, r) ← word r
  let (taken, r) ← word r
  let (flushed, r) ← word r
  let (finished, r) ← word r
  let (underruns, r) ← word r
  let (silence, _) ← word r
  if version != 1 then throw (bad 0 "version")
  if flags > 1 then throw (bad 4 "flags")
  return { paused := flags == 1, capacity := capacity.toNat, error := error.toInt, written,
           taken, flushed, finished, underruns, silence }

/-- Decode the 64 bytes of a status. Any other size, an unknown version or flag, positions out
of order, more frames in the ring than it holds, or a count above `maxCount` is an error. -/
def decode (b : ByteArray) : Result Report :=
  if b.size ≠ size then .error (bad 0 "size")
  else match parse b with
    | .error e => .error e
    | .ok r => if r.Valid then .ok r else .error (bad 8 "positions")

/-- What decodes is valid, and had the right size. -/
theorem decode_ok {b : ByteArray} {r : Report} (h : decode b = .ok r) :
    b.size = 64 ∧ r.Valid := by
  unfold decode at h
  split at h
  · cases h
  · rename_i hs
    refine ⟨Decidable.not_not.mp hs, ?_⟩
    split at h
    · cases h
    · split at h
      · rename_i hv; cases h; exact hv
      · cases h

/-- `new` may follow `old`: the ring is the same, and nothing went backwards. -/
def Follows (old new : Report) : Prop :=
  new.capacity = old.capacity ∧ old.written ≤ new.written ∧ old.taken ≤ new.taken ∧
    old.flushed ≤ new.flushed ∧ old.finished ≤ new.finished ∧
    old.underruns ≤ new.underruns ∧ old.silence ≤ new.silence

instance (old new : Report) : Decidable (Follows old new) := by
  unfold Follows; infer_instance

end Report

/-! ## Streams on the device -/

/-- The least time between two looks at a stream that has nothing new to do: 1 ms. -/
def pollFloor : Nat := 1000000

/-- How many looks in a row may find a drain without progress. -/
def maxStalls : Nat := 64

/-- One stream that AudioToolbox plays. -/
structure Line where
  /-- The stream. -/
  key : StreamKey
  /-- The format of its frames. -/
  spec : Spec
  /-- The frames asked for the ring. The ring may be smaller. -/
  ring : Nat
  /-- The frames given to the ring. -/
  written : Nat := 0
  /-- The frames of the last write. -/
  asked : Nat := 0
  /-- The last status. -/
  last : Option Report := none
  /-- The frames in the ring after the last look. -/
  level : Nat := 0
  /-- No frame will follow: close it when everything is played. -/
  draining : Bool := false
  /-- Looks in a row that found the drain without progress. -/
  stalls : Nat := 0
  /-- The time until the next look, if there is a reason for one. -/
  wait : Nat := 0

namespace Line

/-- The position up to which the device has finished, as far as known. -/
def finished (l : Line) : Nat := (l.last.map Report.finished).getD 0

/-- The underruns the session has heard of. -/
def underruns (l : Line) : Nat := (l.last.map Report.underruns).getD 0

/-- The report fits what was written, the ring asked for, and the report before. -/
def Accepts (l : Line) (r : Report) : Prop :=
  r.written = l.written ∧ r.capacity ≤ l.ring ∧ r.error = 0 ∧ ∀ old, l.last = some old → old.Follows r

instance (l : Line) (r : Report) : Decidable (l.Accepts r) :=
  match h : l.last with
  | none => decidable_of_iff (r.written = l.written ∧ r.capacity ≤ l.ring ∧ r.error = 0)
      (by simp [Accepts, h])
  | some old =>
    decidable_of_iff (r.written = l.written ∧ r.capacity ≤ l.ring ∧ r.error = 0 ∧ old.Follows r)
      (by simp [Accepts, h])

/-- The time in which `n` frames are played, at least `pollFloor`. -/
def timeOf (l : Line) (n : Nat) : Nat := max pollFloor (durationUntil l.spec.rate 0 n)

/-- The drain of the line begins. -/
def drain (l : Line) : Line :=
  { l with draining := true, stalls := 0, wait := l.timeOf (l.written - l.finished) }

/-- The line after a report that did not end its drain. -/
def draw (l : Line) (r : Report) : Line :=
  { l with last := some r, level := r.level
           stalls := if l.finished < r.finished then 0 else l.stalls + 1
           wait := l.timeOf (r.written - r.finished) }

/-- The line after a report `r` and a write of `n` frames. With more frames queued, the next
look is when half of the ring is played. -/
def fill (l : Line) (r : Report) (n : Nat) (more : Bool) : Line :=
  let level := r.level + n
  { l with last := some r, level, written := l.written + n, asked := n
           wait := l.timeOf (if more then level - r.capacity / 2 else level) }

/-- How many more looks a drain can survive: every look at it makes this smaller. -/
def patience (l : Line) : Nat :=
  (l.written - l.finished) * (maxStalls + 1) + (maxStalls - l.stalls)

end Line

/-- The frames of one device buffer for a latency target: the three buffers are half of it. -/
def periodFor (latency : Nat) : Nat := min maxPeriod (max 128 (latency / 6))

/-- The frames of the ring for a latency target: the other half, and two buffers at least. -/
def ringFor (latency : Nat) : Nat := min maxRing (max (2 * periodFor latency) (latency / 2))

/-! ## Commands and inputs -/

/-- What the driver has to do: one call of the shim each. The driver keeps the native handle of
each key from `open` until `close`. -/
inductive Command where
  /-- `lgtk_audio_open`; reply `Input.opened`. -/
  | open (key : StreamKey) (spec : Spec) (ring period : Nat)
  /-- `lgtk_audio_write`; reply `Input.wrote` with the frames accepted. -/
  | write (key : StreamKey) (bytes : ByteArray)
  /-- `lgtk_audio_status`; reply `Input.status` with the 64 bytes. -/
  | status (key : StreamKey)
  /-- `lgtk_audio_pause`; no reply when it succeeds. -/
  | pause (key : StreamKey) (paused : Bool)
  /-- `lgtk_audio_flush`; no reply when it succeeds. -/
  | flush (key : StreamKey)
  /-- `lgtk_audio_close`; never a reply. A key without a handle is ignored. -/
  | close (key : StreamKey)
  deriving DecidableEq

/-- What happens to the machine. -/
inductive Input where
  /-- The app asks. -/
  | request (q : Request)
  /-- The reply to `open`: a reason when it failed. -/
  | opened (key : StreamKey) (failure : Option String)
  /-- The reply to `status`: the bytes of the struct. -/
  | status (key : StreamKey) (bytes : ByteArray)
  /-- The reply to `write`: the frames accepted. -/
  | wrote (key : StreamKey) (frames : Nat)
  /-- Any call but `open` and `close` failed. -/
  | failed (key : StreamKey) (reason : String)
  /-- Time passes, in nanoseconds. -/
  | advance (d : Nat)

/-! ## The machine -/

/-- A session with its streams on the device, and the silent device for those that failed. -/
structure State (lim : Limits) where
  /-- The session. -/
  session : Session lim
  /-- The streams that AudioToolbox plays. -/
  lines : List Line := []
  /-- The streams that failed there. -/
  silent : Null.Device := {}

/-- What one step gives. -/
structure Step (lim : Limits) where
  /-- The state after it. -/
  state : State lim
  /-- What the driver has to do now, in order. -/
  commands : List Command := []
  /-- The answer for the app: for `start`, `query` and `stop`. -/
  answer : Option Status := none
  /-- An error for the driver's log. -/
  log : Option Error := none

namespace State

variable {lim : Limits}

/-- A state without streams. -/
def start (lim : Limits) (output : Option DeviceFormat := none) : State lim :=
  { session := .empty lim output }

/-- The line of a key. -/
def find (st : State lim) (k : StreamKey) : Option Line := st.lines.find? fun l => l.key == k

/-- One more line, after the others. -/
def add (st : State lim) (l : Line) : State lim := { st with lines := st.lines ++ [l] }

/-- Forget the line of a key. -/
def drop (st : State lim) (k : StreamKey) : State lim :=
  { st with lines := st.lines.filter fun l => l.key != k }

/-- Change the line of a key. The change must keep the key. -/
def update (st : State lim) (k : StreamKey) (f : Line → Line) : State lim :=
  { st with lines := st.lines.map fun l => if l.key == k then f l else l }

/-- Tell the session that a device stream is gone (`closed` or `failed`). If the stream goes
on, the session describes it again: that is for the silent device, which starts it at once. -/
def gone (st : State lim) (ev : Event) : State lim :=
  let r := st.session.event ev
  { st with
    session := (r.actions.filterMap Null.Device.answer).foldl (fun s e => (s.event e).session)
      r.session
    silent := st.silent.perform r.actions }

/-- Carry out one action of the session. A stream without a line is on the silent device, which
answers every end at once. An `open` is `State.request`'s business. -/
def act (x : State lim × List Command) (a : Action) : State lim × List Command :=
  match a, x.1.find a.key with
  | .cork k p, some _ =>
    (x.1.update k (fun l => { l with wait := 0 }), x.2 ++ [.pause k p])
  | .flush k, some _ => (x.1.update k (fun l => { l with level := 0 }), x.2 ++ [.flush k])
  | .ready k, some _ => (x.1.update k (fun l => { l with wait := 0 }), x.2)
  | .drain k, some _ => (x.1.update k Line.drain, x.2)
  | .close k, some _ => ((x.1.drop k).gone (.closed k), x.2 ++ [.close k])
  | .drain k, none | .close k, none =>
    ({ x.1 with silent := x.1.silent.drop k }.gone (.closed k), x.2)
  | _, _ => x

/-- Carry out actions in order. -/
def acts (st : State lim) (cs : List Command) (as : List Action) : State lim × List Command :=
  as.foldl act (st, cs)

/-- The device stream of a key failed: close it, and go on in silence. -/
def fail (st : State lim) (k : StreamKey) (reason : String) : Step lim :=
  { state := (st.drop k).gone (.failed k reason), commands := [.close k] }

/-- The device stream of a key has played everything: close it. -/
def finish (st : State lim) (k : StreamKey) : Step lim :=
  { state := (st.drop k).gone (.closed k), commands := [.close k] }

/-- One request of the app. -/
def request (st : State lim) (q : Request) : Step lim :=
  let r := st.session.handle q
  let next := { st with session := r.session }
  let x := match r.actions with
    | .open k _ spec latency _ :: rest =>
      -- The session names every stream anew, so this holds; the test is for the proofs.
      if k = st.session.nextKey ∧ k < r.session.nextKey then
        (next.add { key := k, spec, ring := ringFor latency }).acts
          [.open k spec (ringFor latency) (periodFor latency)] rest
      else next.acts [] rest
    | as => next.acts [] as
  { state := x.1, commands := x.2, answer := r.answer, log := r.log }

/-- The reply to `open`. -/
def opened (st : State lim) (k : StreamKey) (failure : Option String) : Step lim :=
  match st.find k, failure with
  | none, _ => { state := st }
  | some _, some reason => { state := (st.drop k).gone (.failed k reason) }
  | some _, none =>
    let r := st.session.event (.started k)
    let x := { st with session := r.session }.acts [] r.actions
    { state := x.1, commands := x.2 }

/-- Fill the ring of a line from the session, after a report. -/
def feed (st : State lim) (l : Line) (r : Report) : Step lim :=
  let s := if l.underruns < r.underruns then (st.session.event (.underflow l.key)).session
    else st.session
  let t := s.event (.take l.key (r.room * l.spec.frameBytes))
  let next := { st with session := t.session }
  match t.pcm with
  | none => next.fail l.key "sound stream without a session entry"
  | some p =>
    if p.spec = l.spec then
      let more := t.session.waiting.contains l.key
      let x := (next.update l.key fun _ => l.fill r p.frames more).acts
        (if p.frames = 0 then [] else [.write l.key p.bytes]) t.actions
      { state := x.1, commands := x.2 }
    else next.fail l.key "sound format changed"

/-- A look at a line that drains: its end, or one look less to come. -/
def drainOn (st : State lim) (l : Line) (r : Report) : Step lim :=
  if r.finished = r.written ∨ (r.finished ≤ l.finished ∧ maxStalls ≤ l.stalls) then
    st.finish l.key
  else { state := st.update l.key fun _ => l.draw r }

/-- The reply to `status`. -/
def status (st : State lim) (k : StreamKey) (bytes : ByteArray) : Step lim :=
  match st.find k with
  | none => { state := st }
  | some l =>
    match Report.decode bytes with
    | .error e => { st.fail k (toString e) with log := some e }
    | .ok r =>
      if l.Accepts r then if l.draining then st.drainOn l r else st.feed l r
      else
        let e : Error := .protocol "AudioQueue" (if r.error = 0 then "status contradicts the last"
          else s!"device error {r.error}")
        { st.fail k (toString e) with log := some e }

/-- The reply to `write`: the ring had room for all of it, or something is wrong. -/
def wrote (st : State lim) (k : StreamKey) (n : Nat) : Step lim :=
  match st.find k with
  | none => { state := st }
  | some l => if n = l.asked then { state := st } else st.fail k "sound ring refused frames"

/-- A call failed. -/
def failed (st : State lim) (k : StreamKey) (reason : String) : Step lim :=
  match st.find k with
  | none => { state := st }
  | some _ => st.fail k reason

/-! ### Time -/

/-- There is a reason to look at the line: it drains, more frames are queued, or the app is
expected to write and the ring has not run dry. -/
def wantsLook (st : State lim) (l : Line) : Bool :=
  l.draining || match st.session.findKey l.key with
    | some e => e.stream.hasFrames || (e.stream.expecting && l.level != 0)
    | none => false

/-- The streams on the silent device whose time runs. -/
def wantsTime (st : State lim) (k : StreamKey) : Bool :=
  Null.wants st.session k && (st.find k).isNone

/-- One demand of the silent device. The sound is thrown away. -/
def demand (x : State lim × List Command) (ev : Event) : State lim × List Command :=
  match ev with
  | .demand k n =>
    if (x.1.find k).isNone then
      let r := x.1.session.event (.demand k n)
      { x.1 with session := r.session }.acts x.2 r.actions
    else x
  | _ => x

/-- Time passes: the silent device plays, and the lines whose time has come are looked at. -/
def advance (st : State lim) (d : Nat) : Step lim :=
  let w := st.wantsTime
  let x := (st.silent.demands lim.audioQueue w d).foldl demand
    ({ st with silent := st.silent.advance w d
               lines := st.lines.map fun l => { l with wait := l.wait - d } }, [])
  { state := x.1
    commands := x.2 ++
      (x.1.lines.filter fun l => x.1.wantsLook l && l.wait == 0).map fun l => .status l.key }

/-- The time until the machine needs its next `advance`, counted from the last; `none` when
nothing plays (M-10). -/
def nextTick (st : State lim) : Option Nat :=
  ((st.lines.filter st.wantsLook).map Line.wait ++
    (st.silent.nextTick st.wantsTime).toList).min?

/-- One input. -/
def step (st : State lim) : Input → Step lim
  | .request q => st.request q
  | .opened k e => st.opened k e
  | .status k b => st.status k b
  | .wrote k n => st.wrote k n
  | .failed k reason => st.failed k reason
  | .advance d => st.advance d

end State

/-! ## Carrying the commands out -/

/-- How many rounds of replies there can be. -/
def Command.rank : Command → Nat
  | .status _ => 3
  | .write _ _ | .open _ _ _ _ | .pause _ _ | .flush _ => 2
  | .close _ => 1

/-- `i` can be the reply to `c`. -/
def Command.Answers (c : Command) (i : Input) : Prop :=
  match c, i with
  | .open k _ _ _, .opened k' _ | .write k _, .wrote k' _ | .status k, .status k' _
  | .write k _, .failed k' _ | .status k, .failed k' _ | .pause k _, .failed k' _
  | .flush k, .failed k' _ => k' = k
  | _, _ => False

/-- Carry out commands and what their replies lead to, `n` rounds deep. `exec` makes the native
call and gives the reply, if the command has one. -/
def carry {lim : Limits} {m : Type → Type} [Monad m] (exec : Command → m (Option Input)) :
    Nat → State lim → List Command → m (State lim)
  | 0, st, _ => pure st
  | n + 1, st, cs => cs.foldlM (init := st) fun st c => do
    match ← exec c with
    | some i => let s := st.step i; carry exec n s.state s.commands
    | none => return st

/-- One request or advance, carried through. The answer and the log are those of the step; the
errors of later rounds are in the status of the stream. -/
def run {lim : Limits} {m : Type → Type} [Monad m] (exec : Command → m (Option Input))
    (st : State lim) (i : Input) : m (Step lim) := do
  let s := st.step i
  let next ← carry exec 3 s.state s.commands
  return { s with state := next, commands := [] }

/-! ## Histories -/

/-- The bytes that commands write to the ring of a key, in order. -/
def written (k : StreamKey) (cs : List Command) : List UInt8 :=
  cs.flatMap fun
    | .write k' b => if k' = k then b.data.toList else []
    | _ => []

/-- A machine with every command it gave, for the statement of M-8. Nothing that runs keeps
one. -/
structure History (lim : Limits) where
  /-- The machine now. -/
  state : State lim
  /-- Its commands so far, in order. -/
  commands : List Command := []

namespace History

variable {lim : Limits}

/-- One input. -/
def step (h : History lim) (i : Input) : History lim :=
  { state := (h.state.step i).state, commands := h.commands ++ (h.state.step i).commands }

/-- Inputs in order. -/
def run (h : History lim) (is : List Input) : History lim := is.foldl step h

end History

/-- The request of the app in an input. -/
def Input.request? : Input → Option Request
  | .request q => some q
  | _ => none

end LeanGtk.Audio.Mac
