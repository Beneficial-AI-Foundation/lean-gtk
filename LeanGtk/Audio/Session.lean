import LeanGtk.Audio.Stream

/-!
# The sound session (Plan.md §4.15 M-5, M-10, §5.10)

`Audio.Session lim` holds every stream of an app. It is pure and total: `Session.step` takes
one request of the app or one event of the device and gives the new session, the answer for
the app, the bytes for the device, and a closed list of `Action`s: what the device layer has
to do next. Nothing is remembered as "still to be done": the actions of a step are all there
is. The null device, the sound-server stream and the macOS driver all sit on this module.

**Names.** The app names a stream by its `StreamId`. The device side uses a `StreamKey`, which
the session gives out once for each stream it opens and never again. So an app may reuse an
id at once, and a late event about the old stream cannot reach the new one: an event whose
key names no entry does nothing.

**Entries.** The session keeps at most `lim.audioStreams` entries, in the order they were
started, with distinct ids and keys. An entry stays after its stream has ended, so that a
later `query` still gets the final counters. It goes when its id is started again, or, oldest
first, when a start needs its place. The status of an id without an entry is the default
one: closed, all counters 0. An id may be started again as soon as its stream is closed.

**Device streams.** A stream that ends may still be playing on the device. Its key is then in
`leaving` until the device reports `closed` (or `failed`). The open streams and the leaving
ones together are at most `lim.audioStreams`, so a device never holds more; a start that
would exceed this is refused.

**Bad requests** never stop anything, and the app sees each in a `Status`:

* A refused `start` (id in use, too many streams, bad format or configuration) is answered
  with `failed reason` and counters 0. A running stream of that id goes on untouched.
* A refused `write` to an entry (too large, a partial frame, after `stop`) changes no counter:
  its frames were not accepted. The first reason is kept as the `fault` of the entry and is
  the state in the next answer about this id, `failed reason`, once. A new start of the id
  discards a fault that was never asked for.
* A request for an id without an entry does nothing. The next `Status` of that id says closed
  with nothing accepted.

`Step.log` has the error of each of these for the driver's log; it is not for the app.

**Failures.** After `failed key` (one stream) or `lost` (the whole device) the streams go on
against a silent device. The step describes each of them again (`open`, `cork`, `ready`) for
that device, under the same key. After `lost`, a new stream starts out failed, with the
reason, and belongs to the silent device too.

**Waking up.** A device that grants credit is woken by its own peer; it has something to write
for the streams in `waiting`. A device that runs against a clock needs the next tick only
while `needsTick`: some stream is started, not paused, not closed, and has frames queued, or
has run out of them and the gap is still to be counted. When it is false, feeding the streams
changes no status and gives only silence, so a poll needs no timeout for sound (M-10). A stream
that the app does not feed is counted dry once and then asks for nothing. `needsClock` says
more: silence given now is part of the sound, because a stream is expecting some. A recording
needs it; a device that plays to nobody does not. A leaving stream asks for nothing: the device reports its end.

**Cost.** Each step is linear in the entries plus the frames moved in one stream.
-/

namespace LeanGtk.Audio

namespace Stream

variable {lim : Limits}

/-! ## What a stream wants from its device -/

/-- A device that grants credit would get frames now: the stream is started, not paused, not
closed, and has frames queued. -/
def hasFrames (st : Stream lim) : Bool := st.serving && st.queue.queued != 0

/-- Time matters to the stream: a device that feeds itself from it at a steady rate would get
frames now, or silence in place of sound. -/
def wantsTime (st : Stream lim) : Bool := st.hasFrames || st.expecting

/-- A clocked device must look at the stream again: it would get frames, or find a gap that has
not been counted. -/
def wantsTick (st : Stream lim) : Bool := st.hasFrames || st.alert

/-- A stream that must be looked at is one to which time matters. -/
theorem wantsTime_of_wantsTick {st : Stream lim} (h : st.wantsTick = true) :
    st.wantsTime = true := by
  simp only [wantsTick, alert, wantsTime, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  exact h.imp id And.left

/-- A stream without frames for the device gives a credit device nothing and stays as it
is. -/
theorem take_of_not_hasFrames {st : Stream lim} (h : st.hasFrames = false) (c : Nat) :
    st.take c = (Pcm.empty st.deviceSpec, st) := by
  cases hs : st.serving with
  | false => exact take_of_not_serving hs c
  | true =>
    refine take_of_quiescent ?_ c
    simp only [hasFrames, hs, Bool.true_and, bne_eq_false_iff_eq] at h
    simp [quiescent, h]

namespace History

/-- A closed stream stays closed, whatever happens to it. -/
theorem isClosed_step (h : History lim) (op : Op) (hc : h.stream.isClosed = true) :
    (h.step op).stream.isClosed = true := by
  have hs : h.stream.serving = false := by simp [serving, hc]
  have hl : h.stream.phase ≠ .live := by
    intro e; simp [isClosed, e] at hc
  have hd : h.stream.phase ≠ .draining := by
    intro e; simp [isClosed, e] at hc
  cases op with
  | write b =>
    unfold step
    dsimp only
    split
    · rename_i st hw; exact absurd (write_eq_ok hw).1 hl
    · exact hc
  | take c => simp only [step, take_of_not_serving hs]; exact hc
  | demand n =>
    unfold step Stream.demand
    dsimp only
    by_cases hn : n ≤ lim.audioQueue
    · simp only [hn, ↓reduceIte]
      rcases h.stream.feed_cases n with ⟨_, e⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [e]; exact hc
      · rw [hs] at h1; cases h1
      · rw [hs] at h1; cases h1
    · simp only [hn, ↓reduceIte]; exact hc
  | flush =>
    simp only [step, Stream.flush, settle, isClosed, hd, false_and, ↓reduceIte]
    exact hc
  | underflow =>
    simp only [step, deviceUnderflow]
    split <;> exact hc
  | stop d => simp only [step, Stream.stop, hc, ↓reduceIte]
  | _ => exact hc

/-- A closed stream stays closed over any run. -/
theorem isClosed_run (h : History lim) (ops : List Op) (hc : h.stream.isClosed = true) :
    (h.run ops).stream.isClosed = true := by
  unfold run
  induction ops generalizing h with
  | nil => exact hc
  | cons op ops ih => exact ih _ (h.isClosed_step op hc)

end History

end Stream

/-! ## The interface to the device -/

/-- The name of a stream on the device side. Each is used for one stream only. -/
abbrev StreamKey := Nat

/-- What the device layer has to do, in the order given. A device ignores a key it does not
hold. -/
inductive Action where
  /-- Open a stream: the app's name for it (for labels only), the format of the frames it will
  get, the latency target and the cap of the local queue, both in frames. The device answers
  with `Event.started` or `Event.failed`. -/
  | open (key : StreamKey) (id : StreamId) (spec : Spec) (latency cap : Nat)
  /-- Hold the device's own buffer (`true`) or let it go on (`false`). -/
  | cork (key : StreamKey) (paused : Bool)
  /-- Drop what the device has buffered. -/
  | flush (key : StreamKey)
  /-- No frame will follow: play what is buffered, end the stream, then report
  `Event.closed`. -/
  | drain (key : StreamKey)
  /-- End the stream now, also while it drains, then report `Event.closed`. -/
  | close (key : StreamKey)
  /-- There are frames to fetch: with the credit it has, the device should take. -/
  | ready (key : StreamKey)
  deriving DecidableEq, Repr

/-- The stream an action is about. -/
def Action.key : Action → StreamKey
  | .open k _ _ _ _ | .cork k _ | .flush k | .drain k | .close k | .ready k => k

/-- What a device reports, and how it fetches frames. -/
inductive Event where
  /-- The stream is open and takes frames. -/
  | started (key : StreamKey)
  /-- The stream failed. A silent device takes its place. -/
  | failed (key : StreamKey) (reason : String)
  /-- The whole device failed. A silent device takes its place, for every stream. -/
  | lost (reason : String)
  /-- The device ran out of sound. -/
  | underflow (key : StreamKey)
  /-- The device has ended the stream. If the app has not, this is a failure. -/
  | closed (key : StreamKey)
  /-- The device takes frames for `credit` bytes of its format. -/
  | take (key : StreamKey) (credit : Nat)
  /-- The device must be fed `n` frames, at most `lim.audioQueue`. -/
  | demand (key : StreamKey) (n : Nat)
  deriving DecidableEq, Repr

/-- The stream an event is about; `lost` is about all. -/
def Event.key? : Event → Option StreamKey
  | .started k | .failed k _ | .underflow k | .closed k | .take k _ | .demand k _ => some k
  | .lost _ => none

/-- One input of the session. -/
inductive Input where
  /-- The app asks. -/
  | request (r : Request)
  /-- The device reports or fetches. -/
  | device (e : Event)

namespace Session

variable {lim : Limits}

/-- A stream in a session. -/
structure Entry (lim : Limits) where
  /-- The app's name for it. -/
  id : StreamId
  /-- The device's name for it. -/
  key : StreamKey
  /-- The stream. -/
  stream : Stream lim
  /-- Why a write was refused, until a `Status` has said so. -/
  fault : Option String := none

/-- The status for the app: that of the stream, but a fault not yet reported is the state. -/
def Entry.report (e : Entry lim) : Status :=
  match e.fault with
  | some reason => { e.stream.status with state := .failed reason }
  | none => e.stream.status

/-- The answer to a refused start. -/
def refused (reason : String) : Status := { state := .failed reason }

/-- The error of a start whose id has a stream that has not ended. -/
def inUse : Error := .invalidArgument "sound stream id is in use"

/-- The error of a request about an id without an entry. -/
def unknown : Error := .notFound "sound stream"

/-- The reason of a stream that the device ended by itself. -/
def closedByDevice : String := "the sound device closed the stream"

/-- `ready`, if the stream has frames for the device. -/
def readyFor (key : StreamKey) (st : Stream lim) : List Action :=
  if st.hasFrames then [.ready key] else []

/-- The description of a stream for a device that does not know it. -/
def describe (e : Entry lim) : List Action :=
  .open e.key e.id e.stream.deviceSpec e.stream.latency e.stream.cap ::
    ((if e.stream.paused then [.cork e.key true] else []) ++ readyFor e.key e.stream)

/-! ## One entry -/

/-- What an input does to the entry it is about. -/
structure Change (lim : Limits) where
  /-- The stream after it. -/
  stream : Stream lim
  /-- The fault after it. -/
  fault : Option String
  /-- The answer for the app. -/
  answer : Option Status := none
  /-- Frames for the device. -/
  pcm : Option Pcm := none
  /-- What the device has to do. -/
  actions : List Action := []
  /-- An error for the log. -/
  log : Option Error := none

/-- A request to the entry with its id. `tail` says that the stream has ended but the device
may still be playing it. A start that gets here finds its id in use. -/
def Entry.request (e : Entry lim) (tail : Bool) : Request → Change lim
  | .start _ _ _ =>
    { stream := e.stream, fault := e.fault, answer := some (refused (toString inUse))
      log := some inUse }
  | .write _ b =>
    match e.stream.write b with
    | .ok st => { stream := st, fault := e.fault, actions := readyFor e.key st }
    | .error err =>
      { stream := e.stream, fault := some (e.fault.getD (toString err)), log := some err }
  | .pause _ paused =>
    { stream := e.stream.setPaused paused, fault := e.fault
      actions :=
        if e.stream.isClosed ∨ e.stream.paused = paused then []
        else .cork e.key paused :: readyFor e.key (e.stream.setPaused paused) }
  | .flush _ =>
    { stream := e.stream.flush, fault := e.fault
      actions :=
        if e.stream.isClosed then []
        else if e.stream.flush.isClosed then [.close e.key] else [.flush e.key] }
  | .gain _ g => { stream := e.stream.setGain g, fault := e.fault }
  | .query _ => { stream := e.stream, fault := none, answer := some e.report }
  | .stop _ drain =>
    { stream := e.stream.stop drain, fault := none
      answer := some { e with stream := e.stream.stop drain }.report
      actions :=
        if e.stream.isClosed then if tail ∧ drain = false then [.close e.key] else []
        else if (e.stream.stop drain).isClosed then
          -- A held device would never finish a drain.
          if drain ∧ e.stream.paused = false then [.drain e.key] else [.close e.key]
        else [] }

/-- The failure of the device of one entry: an ended stream stays as it is, any other goes on
and is described for the silent device. -/
def Entry.fail (e : Entry lim) (reason : String) : Change lim :=
  if e.stream.isClosed then { stream := e.stream, fault := e.fault }
  else
    { stream := e.stream.deviceFailed reason, fault := e.fault
      actions := describe { e with stream := e.stream.deviceFailed reason } }

/-- `drain`, if a handover ended the stream. -/
def drained (e : Entry lim) (st : Stream lim) : List Action :=
  if st.isClosed ∧ e.stream.isClosed = false then [.drain e.key] else []

/-- An event of the device for the entry with its key. -/
def Entry.device (e : Entry lim) : Event → Change lim
  | .started _ =>
    { stream := e.stream.deviceStarted, fault := e.fault
      actions := readyFor e.key e.stream.deviceStarted }
  | .failed _ reason | .lost reason => e.fail reason
  | .closed _ => e.fail closedByDevice
  | .underflow _ => { stream := e.stream.deviceUnderflow, fault := e.fault }
  | .take _ credit =>
    let (p, st) := e.stream.take credit
    { stream := st, fault := e.fault, pcm := some p, actions := drained e st }
  | .demand _ n =>
    match e.stream.demand n with
    | .ok (p, st) => { stream := st, fault := e.fault, pcm := some p, actions := drained e st }
    | .error err => { stream := e.stream, fault := e.fault, log := some err }

/-! ### An entry follows the machine of its stream -/

/-- What an input means for the stream of an entry, as operations of `Stream.History`. -/
def opsFor (e : Entry lim) : Input → List Stream.Op
  | .request r =>
    if r.id = e.id then
      match r with
      | .write _ b => [.write b]
      | .pause _ paused => [.pause paused]
      | .flush _ => [.flush]
      | .gain _ g => [.gain g]
      | .stop _ drain => [.stop drain]
      | .start _ _ _ | .query _ => []
    else []
  | .device (.lost reason) => if e.stream.isClosed then [] else [.failed reason]
  | .device ev =>
    if ev.key? = some e.key then
      match ev with
      | .started _ => [.started]
      | .failed _ reason => if e.stream.isClosed then [] else [.failed reason]
      | .closed _ => if e.stream.isClosed then [] else [.failed closedByDevice]
      | .underflow _ => [.underflow]
      | .take _ credit => [.take credit]
      | .demand _ n => [.demand n]
      | .lost _ => []
    else []

/-- An event for another key means nothing. -/
theorem opsFor_of_ne {e : Entry lim} {ev : Event} {k : StreamKey} (hk : ev.key? = some k)
    (h : ev.key? ≠ some e.key) : opsFor e (.device ev) = [] := by
  cases ev <;> simp_all [opsFor, Event.key?]

/-- The bytes of a buffer that may be missing. -/
def bytesOf : Option Pcm → List UInt8
  | some p => p.bytes.data.toList
  | none => []

/-- The change `c` is what the operations `ops` do to the stream `st`, and hands out what they
hand out. -/
def Follows (st : Stream lim) (ops : List Stream.Op) (st' : Stream lim) (out : List UInt8) :
    Prop :=
  ∀ h : Stream.History lim, h.stream = st →
    (h.run ops).stream = st' ∧ (h.run ops).sent = h.sent ++ out

/-- No operation, no change. -/
theorem Follows.nil (st : Stream lim) : Follows st [] st [] := by
  intro h hs; exact ⟨hs, (List.append_nil _).symm⟩

/-- A stream that has closed stays closed. -/
theorem Follows.closed {st st' : Stream lim} {ops : List Stream.Op} {out : List UInt8}
    (f : Follows st ops st' out) (hc : st.isClosed = true) : st'.isClosed = true := by
  rw [← (f { stream := st } rfl).1]
  exact Stream.History.isClosed_run _ ops hc

/-- A request follows the machine. -/
theorem Entry.follows_request (e : Entry lim) (tail : Bool) (r : Request) (hr : r.id = e.id) :
    Follows e.stream (opsFor e (.request r)) (e.request tail r).stream
      (bytesOf (e.request tail r).pcm) := by
  intro h hs
  cases r with
  | write id b =>
    replace hr : id = e.id := hr
    simp only [opsFor, Request.id, hr, ↓reduceIte, Entry.request, Stream.History.run,
      List.foldl_cons, List.foldl_nil, Stream.History.step, hs]
    split <;> simp_all [bytesOf]
  | _ =>
    replace hr : _ = e.id := hr
    simp only [opsFor, hr, ↓reduceIte, Entry.request, Stream.History.run,
      List.foldl_cons, List.foldl_nil, Stream.History.step, hs, bytesOf, List.append_nil,
      and_self]

/-- A failure follows the machine. -/
theorem Entry.follows_fail (e : Entry lim) (reason : String) :
    Follows e.stream (if e.stream.isClosed then [] else [.failed reason])
      (e.fail reason).stream (bytesOf (e.fail reason).pcm) := by
  unfold Entry.fail
  split
  · exact .nil _
  · intro h hs
    refine ⟨?_, (List.append_nil _).symm⟩
    show h.stream.deviceFailed reason = _
    rw [hs]

/-- An event follows the machine. -/
theorem Entry.follows_device (e : Entry lim) (ev : Event)
    (hk : ev.key? = some e.key ∨ ev.key? = none) :
    Follows e.stream (opsFor e (.device ev)) (e.device ev).stream
      (bytesOf (e.device ev).pcm) := by
  cases ev with
  | lost r => exact e.follows_fail r
  | failed k r =>
    simp only [Event.key?, reduceCtorEq, or_false] at hk
    simp only [opsFor, Event.key?, hk, ↓reduceIte]; exact e.follows_fail r
  | closed k =>
    simp only [Event.key?, reduceCtorEq, or_false] at hk
    simp only [opsFor, Event.key?, hk, ↓reduceIte]; exact e.follows_fail _
  | demand k n =>
    simp only [Event.key?, reduceCtorEq, or_false] at hk
    intro h hs
    simp only [opsFor, Event.key?, hk, ↓reduceIte, Entry.device, Stream.History.run,
      List.foldl_cons, List.foldl_nil, Stream.History.step, hs]
    split <;> simp_all [bytesOf]
  | _ k =>
    simp only [Event.key?, reduceCtorEq, or_false] at hk
    intro h hs
    simp [opsFor, Event.key?, hk, Entry.device, Stream.History.run, Stream.History.step, hs,
      bytesOf]

/-! ## The entries -/

/-- How many streams have not ended. -/
def openCount (es : List (Entry lim)) : Nat := es.countP fun e => !e.stream.isClosed

/-- Replace the stream and the fault of the entry with this key. -/
def setEntry (es : List (Entry lim)) (key : StreamKey) (st : Stream lim)
    (fault : Option String) : List (Entry lim) :=
  es.map fun e => if e.key = key then { e with stream := st, fault } else e

/-- What holds of the entries, the leaving keys and the next key of every session. -/
structure WellFormed (lim : Limits) (entries : List (Entry lim)) (leaving : List StreamKey)
    (nextKey : StreamKey) : Prop where
  /-- Each id has at most one entry. -/
  ids : (entries.map Entry.id).Nodup
  /-- Each key has at most one entry. -/
  keys : (entries.map Entry.key).Nodup
  /-- The keys in use were given out before. -/
  keys_lt : ∀ e ∈ entries, e.key < nextKey
  /-- So were the leaving ones. -/
  leaving_lt : ∀ k ∈ leaving, k < nextKey
  /-- Each leaving key is listed once. -/
  leaving_nodup : leaving.Nodup
  /-- Only streams that have ended are leaving. -/
  leaving_closed : ∀ e ∈ entries, e.key ∈ leaving → e.stream.isClosed = true
  /-- The entries are bounded. -/
  room : entries.length ≤ lim.audioStreams
  /-- The streams a device may hold are bounded. -/
  devices : openCount entries + leaving.length ≤ lim.audioStreams

/-- The ids do not change. -/
theorem map_id_setEntry (es : List (Entry lim)) (k : StreamKey) (st : Stream lim)
    (f : Option String) : (setEntry es k st f).map Entry.id = es.map Entry.id := by
  unfold setEntry
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  split <;> rfl

/-- The keys do not change. -/
theorem map_key_setEntry (es : List (Entry lim)) (k : StreamKey) (st : Stream lim)
    (f : Option String) : (setEntry es k st f).map Entry.key = es.map Entry.key := by
  unfold setEntry
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  split <;> rfl

/-- Replacing nothing. -/
theorem setEntry_of_not_mem {es : List (Entry lim)} {k : StreamKey}
    (h : k ∉ es.map Entry.key) (st : Stream lim) (f : Option String) :
    setEntry es k st f = es := by
  unfold setEntry
  refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
  have : e.key ≠ k := fun hk => h (List.mem_map.mpr ⟨e, he, hk⟩)
  simp only [this, ↓reduceIte, id]

/-- With distinct keys, an entry is known by its key. -/
theorem eq_of_key {es : List (Entry lim)} (hn : (es.map Entry.key).Nodup) {a b : Entry lim}
    (ha : a ∈ es) (hb : b ∈ es) (h : a.key = b.key) : a = b := by
  induction es with
  | nil => cases ha
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, hb', h.symm⟩) hn.1
    · exact absurd (List.mem_map.mpr ⟨a, ha', h⟩) hn.1
    · exact ih hn.2 ha' hb'

/-- With distinct ids, an entry is known by its id. -/
theorem eq_of_id {es : List (Entry lim)} (hn : (es.map Entry.id).Nodup) {a b : Entry lim}
    (ha : a ∈ es) (hb : b ∈ es) (h : a.id = b.id) : a = b := by
  induction es with
  | nil => cases ha
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, hb', h.symm⟩) hn.1
    · exact absurd (List.mem_map.mpr ⟨a, ha', h⟩) hn.1
    · exact ih hn.2 ha' hb'

/-- Putting back what was there changes nothing. -/
theorem setEntry_self {es : List (Entry lim)} (hn : (es.map Entry.key).Nodup) {e : Entry lim}
    (he : e ∈ es) : setEntry es e.key e.stream e.fault = es := by
  unfold setEntry
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
  split
  · rename_i hk; rw [eq_of_key hn hx he hk]; rfl
  · rfl

/-- The count of open streams after one was replaced. -/
theorem openCount_setEntry {es : List (Entry lim)} (hn : (es.map Entry.key).Nodup)
    {e : Entry lim} (he : e ∈ es) (st : Stream lim) (f : Option String) :
    openCount (setEntry es e.key st f) + (if e.stream.isClosed then 0 else 1) =
      openCount es + (if st.isClosed then 0 else 1) := by
  induction es with
  | nil => cases he
  | cons x es ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases hk : x.key = e.key
    · have hx : x = e := by
        rcases List.mem_cons.mp he with rfl | h
        · rfl
        · exact absurd (List.mem_map.mpr ⟨e, h, hk.symm⟩) hn.1
      subst hx
      have h1 := setEntry_of_not_mem hn.1 st f
      unfold setEntry at h1 ⊢
      rw [List.map_cons, h1]
      simp only [openCount, List.countP_cons, ↓reduceIte]
      cases x.stream.isClosed <;> cases st.isClosed <;> simp
    · have he' : e ∈ es := by
        rcases List.mem_cons.mp he with rfl | h
        · exact absurd rfl hk
        · exact h
      have := ih hn.2 he'
      unfold setEntry at this ⊢
      simp only [openCount, List.map_cons, List.countP_cons, hk, ↓reduceIte] at this ⊢
      omega

/-- The keys that leave after the stream of `e` became `st`. -/
def leavingAfter (leaving : List StreamKey) (e : Entry lim) (st : Stream lim) :
    List StreamKey :=
  if st.isClosed ∧ e.stream.isClosed = false then leaving ++ [e.key] else leaving

/-- Replacing a stream keeps the entries well formed, if it does not open a closed one. -/
theorem WellFormed.setEntry {es : List (Entry lim)} {lv : List StreamKey} {n : StreamKey}
    (w : WellFormed lim es lv n) {e : Entry lim} (he : e ∈ es) (st : Stream lim)
    (f : Option String) (hc : e.stream.isClosed = true → st.isClosed = true) :
    WellFormed lim (setEntry es e.key st f) (leavingAfter lv e st) n := by
  have hnot : e.stream.isClosed = false → e.key ∉ lv := by
    intro h hm; rw [w.leaving_closed e he hm] at h; cases h
  have hcount := openCount_setEntry w.keys he st f
  constructor
  · rw [map_id_setEntry]; exact w.ids
  · rw [map_key_setEntry]; exact w.keys
  · intro x hx
    have : x.key ∈ (Session.setEntry es e.key st f).map Entry.key := List.mem_map_of_mem hx
    rw [map_key_setEntry] at this
    obtain ⟨y, hy, hk⟩ := List.mem_map.mp this
    rw [← hk]; exact w.keys_lt y hy
  · intro k hk
    unfold leavingAfter at hk
    split at hk
    · rcases List.mem_append.mp hk with hk | hk
      · exact w.leaving_lt k hk
      · rw [List.mem_singleton.mp hk]; exact w.keys_lt e he
    · exact w.leaving_lt k hk
  · unfold leavingAfter
    split
    · rename_i h
      rw [List.nodup_append]
      refine ⟨w.leaving_nodup, by simp, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton.mp hb] at hab
      exact hnot h.2 (hab ▸ ha)
    · exact w.leaving_nodup
  · intro x hx hk
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    by_cases hye : y.key = e.key
    · simp only [hye, ↓reduceIte] at hk ⊢
      unfold leavingAfter at hk
      split at hk
      · rename_i h; exact h.1
      · exact hc (w.leaving_closed e he hk)
    · simp only [hye, ↓reduceIte] at hk ⊢
      refine w.leaving_closed y hy ?_
      unfold leavingAfter at hk
      split at hk
      · rcases List.mem_append.mp hk with hk | hk
        · exact hk
        · exact absurd (List.mem_singleton.mp hk) hye
      · exact hk
  · unfold Session.setEntry; rw [List.length_map]; exact w.room
  · have := w.devices
    unfold leavingAfter
    cases h1 : e.stream.isClosed <;> cases h2 : st.isClosed <;>
      simp only [h1, h2, Bool.false_eq_true, and_self, and_true, and_false,
        reduceCtorEq, ↓reduceIte, List.length_append, List.length_singleton] at hcount ⊢ <;>
      first
        | omega
        | (have := hc h1; rw [h2] at this; cases this)

/-- The entries that stay when `id` is started: those of other ids, and without the oldest one
that has ended when there would be no place left. -/
def makeRoom (lim : Limits) (es : List (Entry lim)) (id : StreamId) : List (Entry lim) :=
  let others := es.filter fun e => e.id != id
  if others.length < lim.audioStreams then others
  else others.eraseP fun e => e.stream.isClosed

/-- What stays was there. -/
theorem makeRoom_sublist (es : List (Entry lim)) (id : StreamId) :
    (makeRoom lim es id).Sublist es := by
  unfold makeRoom
  dsimp only
  split
  · exact List.filter_sublist
  · exact List.eraseP_sublist.trans List.filter_sublist

/-- The other ids stay out of the way. -/
theorem id_ne_of_mem_makeRoom {es : List (Entry lim)} {id : StreamId} {e : Entry lim}
    (h : e ∈ makeRoom lim es id) : e.id ≠ id := by
  have h' : e ∈ es.filter fun e => e.id != id := by
    unfold makeRoom at h
    dsimp only at h
    split at h
    · exact h
    · exact List.mem_of_mem_eraseP h
  simpa using (List.mem_filter.mp h').2

/-- If not every place is taken by an open stream, there is room. -/
theorem length_makeRoom {es : List (Entry lim)} (id : StreamId)
    (hr : es.length ≤ lim.audioStreams) (ho : openCount es < lim.audioStreams) :
    (makeRoom lim es id).length < lim.audioStreams := by
  unfold makeRoom
  dsimp only
  split
  · assumption
  · rename_i h
    have hl := List.length_filter_le (fun e : Entry lim => e.id != id) es
    have hs : (es.filter fun e => e.id != id).Sublist es := List.filter_sublist
    have hc := hs.countP_le (p := fun e : Entry lim => !e.stream.isClosed)
    generalize es.filter (fun e => e.id != id) = xs at h hl hc
    have hx : ∃ e ∈ xs, e.stream.isClosed = true := by
      apply Classical.byContradiction
      intro hn
      have : xs.countP (fun e : Entry lim => !e.stream.isClosed) = xs.length := by
        rw [List.countP_eq_length]
        intro e he
        cases hce : e.stream.isClosed with
        | false => rfl
        | true => exact absurd ⟨e, he, hce⟩ hn
      unfold openCount at ho
      omega
    obtain ⟨e, he, hce⟩ := hx
    rw [List.length_eraseP_of_mem he hce]
    have : 0 < xs.length := List.length_pos_of_mem he
    omega

/-- Adding a new entry keeps the entries well formed. -/
theorem WellFormed.start {es : List (Entry lim)} {lv : List StreamKey} {n : StreamKey}
    (w : WellFormed lim es lv n) (id : StreamId) (st : Stream lim)
    (h : openCount es + lv.length < lim.audioStreams) :
    WellFormed lim (makeRoom lim es id ++ [{ id, key := n, stream := st }]) lv (n + 1) := by
  have hs := makeRoom_sublist es id
  constructor
  · rw [List.map_append, List.nodup_append]
    refine ⟨(hs.map _).nodup w.ids, by simp, ?_⟩
    intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    exact id_ne_of_mem_makeRoom he (hab.trans hb)
  · rw [List.map_append, List.nodup_append]
    refine ⟨(hs.map _).nodup w.keys, by simp, ?_⟩
    intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    exact Nat.ne_of_lt (w.keys_lt e (hs.subset he)) (hab.trans hb)
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact Nat.lt_succ_of_lt (w.keys_lt e (hs.subset he))
    · rw [List.mem_singleton.mp he]; exact Nat.lt_succ_self n
  · exact fun k hk => Nat.lt_succ_of_lt (w.leaving_lt k hk)
  · exact w.leaving_nodup
  · intro e he hk
    rcases List.mem_append.mp he with he | he
    · exact w.leaving_closed e (hs.subset he) hk
    · rw [List.mem_singleton.mp he] at hk
      exact absurd (w.leaving_lt n hk) (Nat.lt_irrefl n)
  · have := length_makeRoom (lim := lim) id w.room (by omega)
    simp only [List.length_append, List.length_singleton]
    omega
  · have h1 : openCount (makeRoom lim es id) ≤ openCount es := hs.countP_le
    have h2 : openCount (makeRoom lim es id ++ [{ id, key := n, stream := st }]) ≤
        openCount (makeRoom lim es id) + 1 := by
      unfold openCount
      rw [List.countP_append]
      exact Nat.add_le_add_left List.countP_le_length _
    omega

/-- A device stream is gone. -/
theorem WellFormed.release {es : List (Entry lim)} {lv : List StreamKey} {n : StreamKey}
    (w : WellFormed lim es lv n) (k : StreamKey) :
    WellFormed lim es (lv.filter (· != k)) n where
  ids := w.ids
  keys := w.keys
  keys_lt := w.keys_lt
  leaving_lt := fun x hx => w.leaving_lt x (List.mem_filter.mp hx).1
  leaving_nodup := List.filter_sublist.nodup w.leaving_nodup
  leaving_closed := fun e he hk => w.leaving_closed e he (List.mem_filter.mp hk).1
  room := w.room
  devices := by
    have := w.devices
    have := List.length_filter_le (· != k) lv
    omega

/-- The entries after the whole device failed. -/
def failAll (es : List (Entry lim)) (reason : String) : List (Entry lim) :=
  es.map fun e => { e with stream := (e.fail reason).stream }

/-- A failure closes and opens nothing. -/
theorem isClosed_fail (e : Entry lim) (reason : String) :
    (e.fail reason).stream.isClosed = e.stream.isClosed := by
  unfold Entry.fail; split <;> rfl

/-- The failure of the whole device keeps the entries well formed. -/
theorem WellFormed.failAll {es : List (Entry lim)} {lv : List StreamKey} {n : StreamKey}
    (w : WellFormed lim es lv n) (reason : String) :
    WellFormed lim (failAll es reason) [] n where
  ids := by unfold Session.failAll; rw [List.map_map]; exact w.ids
  keys := by unfold Session.failAll; rw [List.map_map]; exact w.keys
  keys_lt := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact w.keys_lt x hx
  leaving_lt := by simp
  leaving_nodup := by simp
  leaving_closed := by simp
  room := by unfold Session.failAll; rw [List.length_map]; exact w.room
  devices := by
    have h := w.devices
    have e : openCount (Session.failAll es reason) = openCount es := by
      unfold openCount Session.failAll
      rw [List.countP_map]
      congr 1
      funext x
      simp only [Function.comp, isClosed_fail]
    rw [e]
    simp only [List.length_nil]
    omega

end Session

/-! ## The session -/

/-- The sound streams of an app (see the module doc). -/
structure Session (lim : Limits) where
  /-- The layout and encoding the device wants; `none` when it takes every stream as it
  is. -/
  output : Option DeviceFormat := none
  /-- The streams, in the order they were started. -/
  entries : List (Session.Entry lim) := []
  /-- Keys of streams that have ended and that the device may still be playing. -/
  leaving : List StreamKey := []
  /-- The key of the next stream. -/
  nextKey : StreamKey := 0
  /-- Why the whole device failed, if it did; the first reason. -/
  lost : Option String := none
  /-- The bounds and the uniqueness of names. -/
  wf : Session.WellFormed lim entries leaving nextKey

namespace Session

variable {lim : Limits}

/-- A session without streams. -/
def empty (lim : Limits) (output : Option DeviceFormat := none) : Session lim where
  output := output
  wf := ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp [openCount]⟩

/-- The empty session. -/
instance : Inhabited (Session lim) := ⟨empty lim⟩

/-- What one step gives. -/
structure Step (lim : Limits) where
  /-- The session after it. -/
  session : Session lim
  /-- The answer for the app: for `start`, `query` and `stop`, and for nothing else. -/
  answer : Option Status := none
  /-- The frames for the device, in its format: for `take` and `demand` with a key that has an
  entry. The device fills in silence for any other. -/
  pcm : Option Pcm := none
  /-- What the device layer has to do, in order. -/
  actions : List Action := []
  /-- An error for the driver's log. -/
  log : Option Error := none

/-! ### Reading -/

/-- The entry of an id. -/
def find (s : Session lim) (id : StreamId) : Option (Entry lim) :=
  s.entries.find? fun e => e.id == id

/-- The entry of a key. -/
def findKey (s : Session lim) (key : StreamKey) : Option (Entry lim) :=
  s.entries.find? fun e => e.key == key

/-- The streams a device may hold now: those that have not ended and those leaving. -/
def deviceStreams (s : Session lim) : Nat := openCount s.entries + s.leaving.length

/-- The keys of the streams with frames for a device that grants credit. -/
def waiting (s : Session lim) : List StreamKey :=
  (s.entries.filter fun e => e.stream.hasFrames).map Entry.key

/-- The time that passes is part of the sound of some stream: frames are played, or silence takes
the place of missing ones. -/
def needsClock (s : Session lim) : Bool := s.entries.any fun e => e.stream.wantsTime

/-- A device that runs against a clock needs its next tick. When this is false, the session
asks for no wake-up (M-10). -/
def needsTick (s : Session lim) : Bool := s.entries.any fun e => e.stream.wantsTick

/-- Without a clock there is no tick. -/
theorem needsTick_of_not_needsClock {s : Session lim} (h : s.needsClock = false) :
    s.needsTick = false := by
  unfold needsTick
  rw [List.any_eq_false]
  intro e he ht
  exact List.any_eq_false.mp h e he (Stream.wantsTime_of_wantsTick ht)

/-- Every stream is paused or has ended; also when there is none. -/
def resting (s : Session lim) : Bool :=
  s.entries.all fun e => e.stream.paused || e.stream.isClosed

/-- A found entry is an entry of that id. -/
theorem find_some {s : Session lim} {id : StreamId} {e : Entry lim} (h : s.find id = some e) :
    e ∈ s.entries ∧ e.id = id :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- An entry is found by its id. -/
theorem find_of_mem {s : Session lim} {e : Entry lim} (h : e ∈ s.entries) :
    s.find e.id = some e := by
  cases hf : s.find e.id with
  | none => exact absurd (List.find?_eq_none.mp hf e h) (by simp)
  | some x => rw [eq_of_id s.wf.ids (find_some hf).1 h (find_some hf).2]

/-- A found entry is an entry of that key. -/
theorem findKey_some {s : Session lim} {k : StreamKey} {e : Entry lim}
    (h : s.findKey k = some e) : e ∈ s.entries ∧ e.key = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- An entry is found by its key. -/
theorem findKey_of_mem {s : Session lim} {e : Entry lim} (h : e ∈ s.entries) :
    s.findKey e.key = some e := by
  cases hf : s.findKey e.key with
  | none => exact absurd (List.find?_eq_none.mp hf e h) (by simp)
  | some x => rw [eq_of_key s.wf.keys (findKey_some hf).1 h (findKey_some hf).2]

/-! ### Steps -/

/-- Put a change into its entry. -/
def apply (s : Session lim) (e : Entry lim) (he : e ∈ s.entries) (c : Change lim)
    (hc : e.stream.isClosed = true → c.stream.isClosed = true) : Step lim where
  session := { s with
    entries := setEntry s.entries e.key c.stream c.fault
    leaving := leavingAfter s.leaving e c.stream
    wf := s.wf.setEntry he c.stream c.fault hc }
  answer := c.answer
  pcm := c.pcm
  actions := c.actions
  log := c.log

/-- A refused start: nothing changes. -/
def refuse (s : Session lim) (err : Error) : Step lim :=
  { session := s, answer := some (refused (toString err)), log := some err }

/-- The operations a stream begins with: after the loss of the device it has failed. -/
def firstOps (lost : Option String) : List Stream.Op :=
  match lost with
  | some reason => [.failed reason]
  | none => []

/-- A new stream, on the device or, after its loss, on the silent one. -/
def onDevice (lost : Option String) (st : Stream lim) : Stream lim :=
  match lost with
  | some reason => st.deviceFailed reason
  | none => st

/-- Open a stream for an id that has none, or one that has ended. -/
def openStream (s : Session lim) (id : StreamId) (spec : Spec) (cfg : StreamConfig) : Step lim :=
  if h : openCount s.entries + s.leaving.length < lim.audioStreams then
    match Stream.create lim spec cfg (s.output.getD spec.deviceFormat) with
    | .error err => s.refuse err
    | .ok st0 =>
      let st := onDevice s.lost st0
      { session := { s with
          entries := makeRoom lim s.entries id ++ [{ id, key := s.nextKey, stream := st }]
          nextKey := s.nextKey + 1
          wf := s.wf.start id st h }
        answer := some st.status
        actions := describe { id, key := s.nextKey, stream := st } }
  else
    s.refuse (.limitExceeded .audioStreams (s.deviceStreams + 1) lim.audioStreams)

/-- A request for an id without an entry. -/
def absent (s : Session lim) : Request → Step lim
  | .start id spec cfg => s.openStream id spec cfg
  | .query _ | .stop _ _ => { session := s, answer := some {} }
  | _ => { session := s, log := some unknown }

/-- A request to the entry of its id. -/
def requestTo (s : Session lim) (r : Request) (e : Entry lim) (he : e ∈ s.entries)
    (hr : r.id = e.id) : Step lim :=
  s.apply e he (e.request (s.leaving.contains e.key) r) (e.follows_request _ r hr).closed

/-- A request for an id with an entry: a start opens a stream if the old one has ended. -/
def present (s : Session lim) (e : Entry lim) (he : e ∈ s.entries) :
    (r : Request) → r.id = e.id → Step lim
  | .start id spec cfg, hr =>
    if e.stream.isClosed then s.openStream id spec cfg
    else s.requestTo (.start id spec cfg) e he hr
  | r, hr => s.requestTo r e he hr

/-- One request of the app. -/
def handle (s : Session lim) (r : Request) : Step lim :=
  match h : s.find r.id with
  | some e => s.present e (find_some h).1 r (find_some h).2.symm
  | none => s.absent r

/-- The device stream of a key is gone, if it was leaving. -/
def release (s : Session lim) (k : StreamKey) : Session lim :=
  { s with leaving := s.leaving.filter (· != k), wf := s.wf.release k }

/-- The session before an event gets to its entry: `failed` and `closed` end the leaving of a
stream. -/
def before (s : Session lim) : Event → Session lim
  | .failed k _ | .closed k => s.release k
  | _ => s

/-- An event for one entry, if its key has one. -/
def eventFor (s : Session lim) (ev : Event) (k : StreamKey) (hk : ev.key? = some k) :
    Step lim :=
  match h : s.findKey k with
  | some e =>
    s.apply e (findKey_some h).1 (e.device ev)
      (e.follows_device ev (.inl (by rw [hk, (findKey_some h).2]))).closed
  | none => { session := s }

/-- The whole device failed. The streams that have not ended go on and are described for the
silent device; the leaving ones are gone. -/
def loseDevice (s : Session lim) (reason : String) : Step lim where
  session := { s with
    entries := failAll s.entries reason
    leaving := []
    lost := some (s.lost.getD reason)
    wf := s.wf.failAll reason }
  actions := s.entries.flatMap fun e => (e.fail reason).actions

/-- One event of the device. -/
def event (s : Session lim) (ev : Event) : Step lim :=
  match h : ev.key? with
  | some k => (s.before ev).eventFor ev k h
  | none =>
    match ev with
    | .lost reason => s.loseDevice reason
    | _ => { session := s }

/-- One input. -/
def step (s : Session lim) : Input → Step lim
  | .request r => s.handle r
  | .device ev => s.event ev

/-! ### Laws -/

/-- The entries after a stream was replaced: the one with that key, and the others as they
were. -/
theorem mem_setEntry {es : List (Entry lim)} {k : StreamKey} {st : Stream lim}
    {f : Option String} {x : Entry lim} (h : x ∈ setEntry es k st f) :
    ∃ e ∈ es, x = if e.key = k then { e with stream := st, fault := f } else e := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  exact ⟨e, he, rfl⟩

/-- Replacing a stream does not touch the entries of other keys. -/
theorem mem_setEntry_of_ne {es : List (Entry lim)} {k : StreamKey} (st : Stream lim)
    (f : Option String) {e : Entry lim} (he : e ∈ es) (h : e.key ≠ k) :
    e ∈ setEntry es k st f :=
  List.mem_map.mpr ⟨e, he, by simp only [h, ↓reduceIte]⟩

/-- The entry of the key after its stream was replaced. -/
theorem mem_setEntry_self {es : List (Entry lim)} (st : Stream lim)
    (f : Option String) {e : Entry lim} (he : e ∈ es) :
    { e with stream := st, fault := f } ∈ setEntry es e.key st f :=
  List.mem_map.mpr ⟨e, he, by simp only [↓reduceIte]⟩

/-- Putting back the same stream and fault gives the same session. -/
theorem apply_same (s : Session lim) (e : Entry lim) (he : e ∈ s.entries) (c : Change lim)
    (hc : e.stream.isClosed = true → c.stream.isClosed = true) (h1 : c.stream = e.stream)
    (h2 : c.fault = e.fault) : (s.apply e he c hc).session = s := by
  obtain ⟨st, f, _, _, _, _⟩ := c
  dsimp only at h1 h2
  subst h1 h2
  have a := setEntry_self s.wf.keys he
  have b : leavingAfter s.leaving e e.stream = s.leaving := by
    unfold leavingAfter; cases e.stream.isClosed <;> simp
  obtain ⟨o, es, lv, n, l, w⟩ := s
  simp only [apply] at a b ⊢
  simp only [a, b]

/-- What `openStream` does: it refuses, or it adds one entry. -/
theorem openStream_cases (s : Session lim) (id : StreamId) (spec : Spec) (cfg : StreamConfig) :
    (∃ err, s.openStream id spec cfg = s.refuse err ∧
        ((lim.audioStreams ≤ s.deviceStreams ∧
            err = .limitExceeded .audioStreams (s.deviceStreams + 1) lim.audioStreams) ∨
          s.deviceStreams < lim.audioStreams ∧
            Stream.create lim spec cfg (s.output.getD spec.deviceFormat) = .error err)) ∨
      ∃ st0, s.deviceStreams < lim.audioStreams ∧
        Stream.create lim spec cfg (s.output.getD spec.deviceFormat) = .ok st0 ∧
        let e : Entry lim := { id, key := s.nextKey, stream := onDevice s.lost st0 }
        let r := s.openStream id spec cfg
        r.session.entries = makeRoom lim s.entries id ++ [e] ∧
          r.session.leaving = s.leaving ∧ r.session.nextKey = s.nextKey + 1 ∧
          r.session.lost = s.lost ∧ r.session.output = s.output ∧
          r.answer = some e.stream.status ∧ r.pcm = none ∧ r.actions = describe e ∧
          r.log = none := by
  unfold openStream
  split
  · rename_i h
    split
    · rename_i err he; exact .inl ⟨err, rfl, .inr ⟨h, he⟩⟩
    · rename_i st0 he; exact .inr ⟨st0, h, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i h; exact .inl ⟨_, rfl, .inl ⟨Nat.le_of_not_lt h, rfl⟩⟩

/-- A request that is no start does nothing without an entry. -/
theorem absent_session (s : Session lim) {r : Request}
    (h : ∀ id spec cfg, r ≠ .start id spec cfg) : (s.absent r).session = s := by
  cases r with
  | start a b c => exact absurd rfl (h a b c)
  | _ => rfl

/-- What `handle` does, by cases: no entry; a start that opens a stream or is refused by the
limits; a request to an entry. -/
theorem handle_cases (s : Session lim) (r : Request) :
    (s.find r.id = none ∧ (∀ id spec cfg, r ≠ .start id spec cfg) ∧ s.handle r = s.absent r) ∨
      (∃ id spec cfg, r = .start id spec cfg ∧
        (∀ e ∈ s.entries, e.id = id → e.stream.isClosed = true) ∧
        s.handle r = s.openStream id spec cfg) ∨
      ∃ (e : Entry lim) (he : e ∈ s.entries) (hr : r.id = e.id),
        s.handle r = s.requestTo r e he hr ∧
        ∀ id spec cfg, r = .start id spec cfg → e.stream.isClosed = false := by
  unfold handle
  split
  · rename_i e h
    obtain ⟨he, hid⟩ := find_some h
    cases r with
    | start id spec cfg =>
      by_cases hc : e.stream.isClosed = true
      · refine .inr (.inl ⟨id, spec, cfg, rfl, ?_, by simp only [present, hc, ↓reduceIte]⟩)
        intro x hx hxi
        rw [eq_of_id s.wf.ids hx he (hxi.trans hid.symm)]
        exact hc
      · exact .inr (.inr ⟨e, he, hid.symm, by simp only [present, hc]; rfl,
          fun _ _ _ _ => by simpa using hc⟩)
    | _ => exact .inr (.inr ⟨e, he, hid.symm, rfl, (fun _ _ _ hr => nomatch hr)⟩)
  · rename_i h
    cases r with
    | start id spec cfg =>
      refine .inr (.inl ⟨id, spec, cfg, rfl, ?_, rfl⟩)
      intro x hx hxi
      have := find_of_mem hx
      rw [hxi] at this
      exact absurd (h.symm.trans this) (by simp)
    | _ => exact .inl ⟨h, (fun _ _ _ hr => nomatch hr), rfl⟩

/-- A request that is no start goes to the entry of its id. -/
theorem handle_of_mem {s : Session lim} {e : Entry lim} (he : e ∈ s.entries) {r : Request}
    (hr : r.id = e.id) (hs : ∀ id spec cfg, r ≠ .start id spec cfg) :
    s.handle r = s.requestTo r e he hr := by
  rcases s.handle_cases r with ⟨h1, _⟩ | ⟨a, b, c, h1, _⟩ | ⟨x, hx, hrx, h3, _⟩
  · rw [hr, find_of_mem he] at h1; cases h1
  · exact absurd h1 (hs a b c)
  · have := eq_of_id s.wf.ids hx he (hrx.symm.trans hr)
    subst this
    exact h3

/-- The session before an event has the same entries, and forgets at most a leaving key. -/
theorem before_eq (s : Session lim) (ev : Event) :
    (s.before ev).entries = s.entries ∧ (s.before ev).nextKey = s.nextKey ∧
      (s.before ev).lost = s.lost ∧ (s.before ev).output = s.output := by
  cases ev <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- An event makes no key leave before it gets to its entry. -/
theorem mem_leaving_before {s : Session lim} {ev : Event} {k : StreamKey}
    (h : k ∈ (s.before ev).leaving) : k ∈ s.leaving := by
  cases ev with
  | failed a b => exact (List.mem_filter.mp h).1
  | closed a => exact (List.mem_filter.mp h).1
  | _ => exact h

/-- What `event` does, by cases: the loss of the device; a key without an entry; an event for
an entry. -/
theorem event_cases (s : Session lim) (ev : Event) :
    (∃ reason, ev = .lost reason ∧ s.event ev = s.loseDevice reason) ∨
      (∃ k, ev.key? = some k ∧ (∀ e ∈ s.entries, e.key ≠ k) ∧
        s.event ev = { session := s.before ev }) ∨
      ∃ (e : Entry lim) (he : e ∈ (s.before ev).entries) (_ : ev.key? = some e.key)
        (hc : e.stream.isClosed = true → (e.device ev).stream.isClosed = true),
        s.event ev = (s.before ev).apply e he (e.device ev) hc := by
  unfold event
  split
  · rename_i k hk
    unfold eventFor
    split
    · rename_i e h
      obtain ⟨he, hke⟩ := findKey_some h
      exact .inr (.inr ⟨e, he, by rw [hk, hke],
        (e.follows_device ev (.inl (by rw [hk, hke]))).closed, rfl⟩)
    · rename_i h
      refine .inr (.inl ⟨k, hk, ?_, rfl⟩)
      intro e he hke
      have := findKey_of_mem (s := s.before ev) ((s.before_eq ev).1 ▸ he)
      rw [hke] at this
      exact absurd (h.symm.trans this) (by simp)
  · rename_i hk
    cases ev with
    | lost r => exact .inl ⟨r, rfl, rfl⟩
    | _ => cases hk

/-- An event with the key of an entry goes to it. -/
theorem event_of_mem {s : Session lim} {e : Entry lim} (he : e ∈ s.entries) {ev : Event}
    (hk : ev.key? = some e.key) :
    ∃ (he' : e ∈ (s.before ev).entries)
      (hc : e.stream.isClosed = true → (e.device ev).stream.isClosed = true),
      s.event ev = (s.before ev).apply e he' (e.device ev) hc := by
  rcases s.event_cases ev with ⟨r, rfl, _⟩ | ⟨k, hk', hn, _⟩ | ⟨x, hx, hkx, hc, h3⟩
  · cases hk
  · exact absurd (Option.some.inj (hk.symm.trans hk')) (hn e he)
  · have := eq_of_key s.wf.keys ((s.before_eq ev).1 ▸ hx) he
      (Option.some.inj (hkx.symm.trans hk))
    subst this
    exact ⟨hx, hc, h3⟩

/-- A request goes to its entry, by the two parts of `requestTo`. -/
theorem requestTo_eq (s : Session lim) (r : Request) (e : Entry lim) (he : e ∈ s.entries)
    (hr : r.id = e.id) :
    (s.requestTo r e he hr).session.entries =
        setEntry s.entries e.key (e.request (s.leaving.contains e.key) r).stream
          (e.request (s.leaving.contains e.key) r).fault ∧
      (s.requestTo r e he hr).session.leaving =
        leavingAfter s.leaving e (e.request (s.leaving.contains e.key) r).stream ∧
      (s.requestTo r e he hr).answer = (e.request (s.leaving.contains e.key) r).answer ∧
      (s.requestTo r e he hr).actions = (e.request (s.leaving.contains e.key) r).actions :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### What the device hears -/

/-- What a change must tell the device: the end of the stream, and new frames to fetch. -/
structure Tells (e : Entry lim) (c : Change lim) : Prop where
  /-- A stream that ends is drained or closed. -/
  ends : e.stream.isClosed = false → c.stream.isClosed = true →
    .drain e.key ∈ c.actions ∨ .close e.key ∈ c.actions
  /-- A stream that gets frames for the device is ready. -/
  ready : e.stream.hasFrames = false → c.stream.hasFrames = true → .ready e.key ∈ c.actions
  /-- Nothing is said of other streams. -/
  own : ∀ a ∈ c.actions, a.key = e.key

/-- `readyFor` says it. -/
theorem mem_readyFor {k : StreamKey} {st : Stream lim} (h : st.hasFrames = true) :
    .ready k ∈ readyFor k st := by simp [readyFor, h]

/-- `readyFor` is about its key. -/
theorem key_readyFor {k : StreamKey} {st : Stream lim} : ∀ a ∈ readyFor k st, a.key = k := by
  intro a ha
  unfold readyFor at ha
  split at ha
  · rw [List.mem_singleton.mp ha]; rfl
  · cases ha

/-- `drained` is about its entry. -/
theorem key_drained {e : Entry lim} {st : Stream lim} : ∀ a ∈ drained e st, a.key = e.key := by
  intro a ha
  unfold drained at ha
  split at ha
  · rw [List.mem_singleton.mp ha]; rfl
  · cases ha

/-- `describe` is about its entry. -/
theorem key_describe {e : Entry lim} : ∀ a ∈ describe e, a.key = e.key := by
  intro a ha
  unfold describe at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · rfl
  · rcases List.mem_append.mp ha with ha | ha
    · split at ha
      · rw [List.mem_singleton.mp ha]; rfl
      · cases ha
    · exact key_readyFor a ha

/-- A stream with frames for the device is serving and has frames queued. -/
theorem hasFrames_iff (st : Stream lim) :
    st.hasFrames = true ↔ st.started = true ∧ st.paused = false ∧ st.isClosed = false ∧
      st.contents ≠ [] := by
  have hq : st.queue.queued = 0 ↔ st.contents = [] := by
    rw [← Queue.length_contents, List.length_eq_zero_iff]; rfl
  unfold Stream.hasFrames Stream.serving
  rw [Bool.and_eq_true, bne_iff_ne, Ne, hq]
  cases st.started <;> cases st.paused <;> cases st.isClosed <;> simp

/-- A write leaves the stream live. -/
theorem isClosed_write {st st' : Stream lim} {b : ByteArray} (h : st.write b = .ok st') :
    st'.isClosed = false := by
  obtain ⟨hl, p, hs, _, _, _, h1, h2, rfl⟩ := Stream.write_eq_ok h
  simp [Stream.isClosed, hl]

/-- Every request tells the device what it must hear. -/
theorem tells_request (e : Entry lim) (tail : Bool) (r : Request) :
    Tells e (e.request tail r) := by
  cases r with
  | start a b c =>
    exact ⟨fun h1 h2 => absurd (h1.symm.trans h2) nofun,
      fun h1 h2 => absurd (h1.symm.trans h2) nofun, nofun⟩
  | query a =>
    exact ⟨fun h1 h2 => absurd (h1.symm.trans h2) nofun,
      fun h1 h2 => absurd (h1.symm.trans h2) nofun, nofun⟩
  | gain a g =>
    exact ⟨fun h1 h2 => absurd (h1.symm.trans h2) nofun,
      fun h1 h2 => absurd (h1.symm.trans h2) nofun, nofun⟩
  | write a b =>
    simp only [Entry.request]
    split
    · rename_i st hw
      exact ⟨fun _ h2 => absurd ((isClosed_write hw).symm.trans h2) nofun,
        fun _ h2 => mem_readyFor h2, key_readyFor⟩
    · exact ⟨fun h1 h2 => absurd (h1.symm.trans h2) nofun,
        fun h1 h2 => absurd (h1.symm.trans h2) nofun, nofun⟩
  | pause a p =>
    refine ⟨fun h1 h2 => absurd (h1.symm.trans h2) nofun, ?_, ?_⟩
    · intro h1 h2
      simp only [Entry.request] at h2 ⊢
      split
      · rename_i h
        rcases h with h | h
        · have h3 := ((hasFrames_iff _).mp h2).2.2.1
          exact absurd (h3.symm.trans h) nofun
        · have : e.stream.setPaused p = e.stream := by subst h; rfl
          rw [this, h1] at h2; cases h2
      · exact List.mem_cons_of_mem _ (mem_readyFor h2)
    · intro x hx
      simp only [Entry.request] at hx
      split at hx
      · cases hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact key_readyFor x hx
  | flush a =>
    refine ⟨?_, ?_, ?_⟩
    · intro h1 h2
      replace h2 : e.stream.flush.isClosed = true := h2
      exact .inr (by simp [Entry.request, h1, h2])
    · intro _ h2
      exact absurd rfl ((hasFrames_iff _).mp h2).2.2.2
    · intro x hx
      simp only [Entry.request] at hx
      split at hx
      · cases hx
      · split at hx <;> rw [List.mem_singleton.mp hx] <;> rfl
  | stop a d =>
    refine ⟨?_, ?_, ?_⟩
    · intro h1 h2
      replace h2 : (e.stream.stop d).isClosed = true := h2
      simp only [Entry.request, h1, h2, Bool.false_eq_true, ↓reduceIte]
      split
      · exact .inl (List.mem_singleton.mpr rfl)
      · exact .inr (List.mem_singleton.mpr rfl)
    · intro h1 h2
      replace h2 : (e.stream.stop d).hasFrames = true := h2
      obtain ⟨a1, a2, a3, a4⟩ := (hasFrames_iff _).mp h2
      have : e.stream.hasFrames = true := by
        rw [hasFrames_iff]
        unfold Stream.stop at a1 a2 a3 a4
        split at a3
        · rename_i hc; rw [hc] at a3; cases a3
        · rename_i hc
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at a1 a2 a4
          split at a3
          · rename_i hd
            simp only [hd, ↓reduceIte] at a1 a2 a4
            exact ⟨a1, a2, by simpa using hc, a4⟩
          · cases a3
      exact absurd (h1.symm.trans this) nofun
    · intro x hx
      simp only [Entry.request] at hx
      split at hx
      · split at hx
        · rw [List.mem_singleton.mp hx]; rfl
        · cases hx
      · split at hx
        · split at hx <;> rw [List.mem_singleton.mp hx] <;> rfl
        · cases hx

/-- A failure tells the silent device what it must hear. -/
theorem tells_fail (e : Entry lim) (reason : String) : Tells e (e.fail reason) := by
  refine ⟨fun h1 h2 => ?_, ?_, ?_⟩
  · rw [isClosed_fail, h1] at h2; cases h2
  · intro h1 h2
    unfold Entry.fail at h2 ⊢
    split
    · rename_i hc; simp only [hc, ↓reduceIte] at h2; rw [h1] at h2; cases h2
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_readyFor h2))
  · intro x hx
    unfold Entry.fail at hx
    split at hx
    · cases hx
    · exact key_describe (e := { e with stream := e.stream.deviceFailed reason }) x hx

/-- A demand gives no frames to a stream without. -/
theorem hasFrames_feed {st : Stream lim} (h : st.hasFrames = false) (n : Nat) :
    (st.feed n).2.hasFrames = false := by
  cases hs : st.serving with
  | false =>
    rcases st.feed_cases n with ⟨_, e⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [e]; exact h
    · rw [hs] at h1; cases h1
    · rw [hs] at h1; cases h1
  | true =>
    have hc : st.contents = [] := by
      simp only [Stream.hasFrames, hs, Bool.true_and, bne_eq_false_iff_eq] at h
      apply List.eq_nil_of_length_eq_zero
      exact (Queue.length_contents st.queue).trans h
    have h2 := (st.handed_feed n).contents
    rw [hc] at h2
    cases hf : (st.feed n).2.hasFrames with
    | false => rfl
    | true => exact absurd (List.append_eq_nil_iff.mp h2).2 ((hasFrames_iff _).mp hf).2.2.2

/-- Every event tells the device what it must hear. -/
theorem tells_device (e : Entry lim) (ev : Event) : Tells e (e.device ev) := by
  have hends : ∀ st : Stream lim, e.stream.isClosed = false → st.isClosed = true →
      .drain e.key ∈ drained e st := by
    intro st h1 h2; simp [drained, h1, h2]
  cases ev with
  | failed k r => exact tells_fail e r
  | lost r => exact tells_fail e r
  | closed k => exact tells_fail e _
  | started k =>
    exact ⟨fun h1 h2 => absurd (h1.symm.trans h2) nofun, fun _ h2 => mem_readyFor h2,
      key_readyFor⟩
  | underflow k =>
    have h3 : (e.device (.underflow k)).stream.isClosed = e.stream.isClosed ∧
        (e.device (.underflow k)).stream.hasFrames = e.stream.hasFrames := by
      simp only [Entry.device, Stream.deviceUnderflow]
      split <;> exact ⟨rfl, rfl⟩
    exact ⟨fun h1 h2 => absurd (h1.symm.trans (h3.1.symm.trans h2)) nofun,
      fun h1 h2 => absurd (h1.symm.trans (h3.2.symm.trans h2)) nofun, nofun⟩
  | take k c =>
    refine ⟨fun h1 h2 => .inl (hends _ h1 h2), ?_, key_drained⟩
    intro h1 h2
    simp only [Entry.device, Stream.take_of_not_hasFrames h1] at h2
    exact absurd (h1.symm.trans h2) nofun
  | demand k n =>
    unfold Entry.device Stream.demand
    dsimp only
    by_cases hn : n ≤ lim.audioQueue
    · simp only [hn, ↓reduceIte]
      refine ⟨fun h1 h2 => .inl (hends _ h1 h2), ?_, key_drained⟩
      intro h1 h2
      exact absurd ((hasFrames_feed h1 n).symm.trans h2) nofun
    · simp only [hn, ↓reduceIte]
      exact ⟨fun h1 h2 => absurd (h1.symm.trans h2) nofun,
        fun h1 h2 => absurd (h1.symm.trans h2) nofun, nofun⟩

/-- The keys in `waiting`. -/
theorem mem_waiting {s : Session lim} {k : StreamKey} :
    k ∈ s.waiting ↔ ∃ e ∈ s.entries, e.key = k ∧ e.stream.hasFrames = true := by
  unfold waiting
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, (List.mem_filter.mp he).1, rfl, (List.mem_filter.mp he).2⟩
  · rintro ⟨e, he, rfl, h⟩
    exact ⟨e, List.mem_filter.mpr ⟨he, h⟩, rfl⟩

/-- What a step must tell the device about a key. -/
def Told (s : Session lim) (r : Step lim) (k : StreamKey) : Prop :=
  (k ∈ r.session.leaving → k ∉ s.leaving → .drain k ∈ r.actions ∨ .close k ∈ r.actions) ∧
    (k ∈ r.session.waiting → k ∉ s.waiting → .ready k ∈ r.actions)

/-- A step that keeps the session has nothing to tell. -/
theorem Told.refl {s : Session lim} {r : Step lim} (h : r.session = s) (k : StreamKey) :
    Told s r k := by
  unfold Told
  rw [h]
  exact ⟨fun h1 h2 => absurd h1 h2, fun h1 h2 => absurd h1 h2⟩

/-- A change that tells the device makes a step that does. -/
theorem Told.apply {s : Session lim} {e : Entry lim} {he : e ∈ s.entries} {c : Change lim}
    {hc : e.stream.isClosed = true → c.stream.isClosed = true} (t : Tells e c) (k : StreamKey) :
    Told s (s.apply e he c hc) k := by
  constructor
  · intro h1 h2
    replace h1 : k ∈ leavingAfter s.leaving e c.stream := h1
    unfold leavingAfter at h1
    split at h1
    · rename_i h
      rcases List.mem_append.mp h1 with h1 | h1
      · exact absurd h1 h2
      · rw [List.mem_singleton.mp h1]; exact t.ends h.2 h.1
    · exact absurd h1 h2
  · intro h1 h2
    obtain ⟨x, hx, hk, hf⟩ := mem_waiting.mp h1
    obtain ⟨y, hy, rfl⟩ := mem_setEntry hx
    by_cases hky : y.key = e.key
    · simp only [hky, ↓reduceIte] at hk hf
      rw [← hk]
      refine t.ready ?_ hf
      cases hh : e.stream.hasFrames with
      | false => rfl
      | true => exact absurd (mem_waiting.mpr ⟨e, he, hk, hh⟩) h2
    · simp only [hky, ↓reduceIte] at hk hf
      exact absurd (mem_waiting.mpr ⟨y, hy, hk, hf⟩) h2

/-- Every step tells the device what it must hear. -/
theorem told_step (s : Session lim) (i : Input) (k : StreamKey) : Told s (s.step i) k := by
  cases i with
  | request r =>
    simp only [step]
    rcases s.handle_cases r with ⟨_, h2, h3⟩ | ⟨id, spec, cfg, rfl, _, h3⟩ | ⟨e, he, hr, h3, _⟩
    · rw [h3]; exact .refl (s.absent_session h2) k
    · rw [h3]
      rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ |
        ⟨st0, _, _, h6, h7, _, _, _, _, _, h8, _⟩
      · rw [h4]; exact .refl rfl k
      · constructor
        · intro h1 h2; rw [h7] at h1; exact absurd h1 h2
        · intro h1 h2
          obtain ⟨x, hx, hk, hf⟩ := mem_waiting.mp h1
          rw [h6] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact absurd (mem_waiting.mpr ⟨x, (makeRoom_sublist _ _).subset hx, hk, hf⟩) h2
          · have hx := List.mem_singleton.mp hx
            subst hx
            rw [h8, ← hk]
            exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_readyFor hf))
    · rw [h3]; exact .apply (tells_request e _ r) k
  | device ev =>
    simp only [step]
    rcases s.event_cases ev with ⟨r, rfl, h3⟩ | ⟨k', hk, hn, h3⟩ | ⟨e, he, hk, hc, h3⟩
    · rw [h3]
      constructor
      · intro h1; cases h1
      · intro h1 h2
        obtain ⟨x, hx, hk, hf⟩ := mem_waiting.mp h1
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        refine List.mem_flatMap.mpr ⟨y, hy, ?_⟩
        rw [← hk]
        refine (tells_fail y r).ready ?_ hf
        cases hh : y.stream.hasFrames with
        | false => rfl
        | true => exact absurd (mem_waiting.mpr ⟨y, hy, hk, hh⟩) h2
    · rw [h3]
      constructor
      · intro h1 h2; exact absurd (mem_leaving_before h1) h2
      · intro h1 h2
        unfold waiting at h1 h2
        rw [(s.before_eq ev).1] at h1
        exact absurd h1 h2
    · rw [h3]
      obtain ⟨t1, t2⟩ := Told.apply (s := s.before ev) (he := he) (hc := hc) (tells_device e ev) k
      constructor
      · intro h1 h2; exact t1 h1 fun h => h2 (mem_leaving_before h)
      · intro h1 h2
        refine t2 h1 ?_
        unfold waiting at h2 ⊢
        rw [(s.before_eq ev).1]
        exact h2

/-! ### Rest (M-10) -/

/-- A stream that is paused or has ended does not serve, so it wants nothing. -/
theorem wants_nothing {st : Stream lim} (h : (st.paused || st.isClosed) = true) :
    st.serving = false ∧ st.hasFrames = false ∧ st.wantsTime = false := by
  have hs : st.serving = false := by
    unfold Stream.serving
    cases hp : st.paused <;> cases hc : st.isClosed <;> simp_all
  refine ⟨hs, ?_, ?_⟩ <;> simp [Stream.hasFrames, Stream.wantsTime, Stream.expecting, hs]

/-- A demand to a stream that is not serving gives silence and does not change it. -/
theorem demand_of_not_serving {st : Stream lim} (h : st.serving = false) (n : Nat) :
    st.demand n = if n ≤ lim.audioQueue then .ok (Pcm.silence st.deviceSpec n, st)
      else .error (.limitExceeded .audioQueue n lim.audioQueue) := by
  unfold Stream.demand
  rcases st.feed_cases n with ⟨_, e⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [e]
  · rw [h] at h1; cases h1
  · rw [h] at h1; cases h1

/-- An event that says a device stream or the whole device is gone. -/
def _root_.LeanGtk.Audio.Event.isFailure : Event → Bool
  | .failed _ _ | .lost _ | .closed _ => true
  | _ => false

/-- What an event does to an entry whose stream is paused or has ended: it stays so, no bytes
but silence come out, and the device has nothing to do, except that after a failure the
silent device hears of the stream. -/
structure Rests (c : Change lim) (ev : Event) : Prop where
  /-- The stream stays paused or ended. -/
  rest : (c.stream.paused || c.stream.isClosed) = true
  /-- What comes out is silence. -/
  silent : ∀ p, c.pcm = some p → ∃ s n, p = Pcm.silence s n
  /-- A device that grants credit gets nothing. -/
  taken : ∀ k credit, ev = .take k credit → bytesOf c.pcm = []
  /-- There is nothing to fetch. -/
  notReady : ∀ k, .ready k ∉ c.actions
  /-- Nothing to do without a failure. -/
  idle : ev.isFailure = false → c.actions = []

/-- The failure of a resting stream. -/
theorem rests_fail (e : Entry lim) (h : (e.stream.paused || e.stream.isClosed) = true)
    (reason : String) (ev : Event) (hf : ev.isFailure = true) : Rests (e.fail reason) ev := by
  have hn : ∀ k credit, ev ≠ .take k credit := by rintro k c rfl; cases hf
  unfold Entry.fail
  split
  · exact ⟨h, nofun, fun k c hk => absurd hk (hn k c), nofun,
      fun h => absurd (hf.symm.trans h) nofun⟩
  · have hr : ((e.stream.deviceFailed reason).paused ||
        (e.stream.deviceFailed reason).isClosed) = true := h
    refine ⟨hr, nofun, fun k c hk => absurd hk (hn k c), ?_,
      fun h => absurd (hf.symm.trans h) nofun⟩
    intro k
    simp only [describe, readyFor, (wants_nothing hr).2.1]
    split <;> simp

/-- Every event leaves a resting stream resting. -/
theorem rests_device (e : Entry lim) (h : (e.stream.paused || e.stream.isClosed) = true)
    (ev : Event) : Rests (e.device ev) ev := by
  have hs := (wants_nothing h).1
  cases ev with
  | failed k r => exact rests_fail e h r _ rfl
  | lost r => exact rests_fail e h r _ rfl
  | closed k => exact rests_fail e h _ _ rfl
  | started k =>
    have hr : (e.stream.deviceStarted.paused || e.stream.deviceStarted.isClosed) = true := h
    have ha : (e.device (.started k)).actions = [] := by
      simp [Entry.device, readyFor, (wants_nothing hr).2.1]
    exact ⟨hr, nofun, nofun, by rw [ha]; simp, fun _ => ha⟩
  | underflow k =>
    have hu : e.stream.deviceUnderflow = e.stream := by
      simp [Stream.deviceUnderflow, Stream.expecting, hs]
    exact ⟨by simpa only [Entry.device, hu] using h, nofun, nofun, nofun, fun _ => rfl⟩
  | take k c =>
    have ha : (e.device (.take k c)).actions = [] := by
      simp [Entry.device, Stream.take_of_not_serving hs, drained]
    refine ⟨?_, ?_, ?_, by rw [ha]; simp, fun _ => ha⟩
    · simpa only [Entry.device, Stream.take_of_not_serving hs] using h
    · intro p hp
      simp only [Entry.device, Stream.take_of_not_serving hs, Option.some.injEq] at hp
      refine ⟨e.stream.deviceSpec, 0, ?_⟩
      rw [← hp]
      refine Pcm.ext_sample ?_ ?_ ?_
      · rfl
      · simp
      · intro f c hf; simp at hf
    · intro _ _ _
      simp only [Entry.device, Stream.take_of_not_serving hs]
      rfl
  | demand k n =>
    have hd := demand_of_not_serving hs n
    by_cases hn : n ≤ lim.audioQueue
    · simp only [hn, ↓reduceIte] at hd
      have e1 : e.device (.demand k n) =
          { stream := e.stream, fault := e.fault
            pcm := some (Pcm.silence e.stream.deviceSpec n) } := by
        simp [Entry.device, hd, drained]
      rw [e1]
      exact ⟨h, fun p hp => ⟨_, _, (Option.some.inj hp).symm⟩, nofun, nofun, fun _ => rfl⟩
    · simp only [hn, ↓reduceIte] at hd
      have e1 : e.device (.demand k n) =
          { stream := e.stream, fault := e.fault
            log := some (.limitExceeded .audioQueue n lim.audioQueue) } := by
        simp [Entry.device, hd]
      rw [e1]
      exact ⟨h, nofun, nofun, nofun, fun _ => rfl⟩

/-! ## Histories -/

/-- The key an input is about, if it is an event for one stream. -/
def _root_.LeanGtk.Audio.Input.key? : Input → Option StreamKey
  | .request _ => none
  | .device ev => ev.key?

/-- A session with the record of its past, for the statements of M-5 and M-8. Nothing that
runs keeps one. -/
structure History (lim : Limits) where
  /-- The session now. -/
  session : Session lim
  /-- For each key, what the inputs meant for its stream since it was opened. -/
  ops : StreamKey → List Stream.Op := fun _ => []
  /-- For each key, every byte the steps returned for it, in order. -/
  sent : StreamKey → List UInt8 := fun _ => []

/-- What an input adds to the operations of a key: the meaning of the input for the entry of
that key (`opsFor`), or, for a stream it opens, how the stream begins. -/
def newOps (s : Session lim) (i : Input) (k : StreamKey) : List Stream.Op :=
  match s.findKey k with
  | some e => opsFor e i
  | none => if k = s.nextKey ∧ (s.step i).session.nextKey ≠ k then firstOps s.lost else []

namespace History

/-- One input. -/
def step (h : History lim) (i : Input) : History lim where
  session := (h.session.step i).session
  ops := fun k => h.ops k ++ h.session.newOps i k
  sent := fun k => h.sent k ++ if i.key? = some k then bytesOf (h.session.step i).pcm else []

/-- Run inputs in order. -/
def run (h : History lim) (is : List Input) : History lim := is.foldl step h

end History

/-- Where an entry after a step comes from: an entry before it with the same names, whose
stream made the operations the input means and handed out the bytes the step returned for it;
or a start that opened it. -/
theorem step_entry (s : Session lim) (i : Input) (x : Entry lim)
    (hx : x ∈ (s.step i).session.entries) :
    (∃ e ∈ s.entries, e.id = x.id ∧ e.key = x.key ∧
      Follows e.stream (opsFor e i) x.stream
        (if i.key? = some e.key then bytesOf (s.step i).pcm else [])) ∨
    ∃ spec cfg st0, i = .request (.start x.id spec cfg) ∧ x.key = s.nextKey ∧
      Stream.create lim spec cfg (s.output.getD spec.deviceFormat) = .ok st0 ∧
      x.stream = onDevice s.lost st0 ∧ (s.step i).session.nextKey = s.nextKey + 1 := by
  cases i with
  | request r =>
    simp only [step, Input.key?, reduceCtorEq, ↓reduceIte] at hx ⊢
    rcases s.handle_cases r with ⟨h1, h2, h3⟩ | ⟨id, spec, cfg, rfl, h2, h3⟩ | ⟨e, he, hr, h3, _⟩
    · have hs : (s.handle r).session = s := by rw [h3]; exact s.absent_session h2
      rw [hs] at hx
      have hne : r.id ≠ x.id := by
        intro h
        rw [h, find_of_mem hx] at h1; cases h1
      exact .inl ⟨x, hx, rfl, rfl, by simp only [opsFor, hne, ↓reduceIte]; exact .nil _⟩
    · rw [h3] at hx ⊢
      rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ | ⟨st0, _, h5, h6, _, h7, _⟩
      · rw [h4] at hx
        exact .inl ⟨x, hx, rfl, rfl, by simp only [opsFor, ite_self]; exact .nil _⟩
      · rw [h6] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact .inl ⟨x, (makeRoom_sublist _ _).subset hx, rfl, rfl, by
            simp only [opsFor, ite_self]; exact .nil _⟩
        · have hx := List.mem_singleton.mp hx
          subst hx
          exact .inr ⟨spec, cfg, st0, rfl, rfl, h5, rfl, h7⟩
    · rw [h3] at hx
      obtain ⟨y, hy, rfl⟩ := mem_setEntry hx
      by_cases hk : y.key = e.key
      · have := eq_of_key s.wf.keys hy he hk
        subst this
        simp only [↓reduceIte]
        refine .inl ⟨y, hy, rfl, rfl, ?_⟩
        have hf := y.follows_request (s.leaving.contains y.key) r hr
        have hp : bytesOf (y.request (s.leaving.contains y.key) r).pcm = [] := by
          cases r with
          | write _ b => simp only [Entry.request]; split <;> rfl
          | _ => rfl
        rw [hp] at hf
        exact hf
      · simp only [hk, ↓reduceIte]
        refine .inl ⟨y, hy, rfl, rfl, ?_⟩
        have hne : r.id ≠ y.id := fun h => hk (by rw [eq_of_id s.wf.ids hy he (h ▸ hr)])
        simp only [opsFor, hne, ↓reduceIte]; exact .nil _
  | device ev =>
    simp only [step, Input.key?] at hx ⊢
    rcases s.event_cases ev with ⟨r, rfl, h3⟩ | ⟨k, hk, hn, h3⟩ | ⟨e, he, hk, hc, h3⟩
    · rw [h3] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      refine .inl ⟨y, hy, rfl, rfl, ?_⟩
      have hp : bytesOf (y.fail r).pcm = [] := by unfold Entry.fail; split <;> rfl
      have := y.follows_fail r
      rw [hp] at this
      exact this
    · rw [h3] at hx
      rw [(s.before_eq ev).1] at hx
      have hne : ev.key? ≠ some x.key := by
        rw [hk]; intro h; exact hn x hx (Option.some.inj h).symm
      refine .inl ⟨x, hx, rfl, rfl, ?_⟩
      rw [opsFor_of_ne hk hne]; simp only [hne, ↓reduceIte]; exact .nil _
    · rw [h3] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := mem_setEntry hx
      rw [(s.before_eq ev).1] at hy he
      by_cases hky : y.key = e.key
      · have := eq_of_key s.wf.keys hy he hky
        subst this
        simp only [↓reduceIte, hk]
        exact .inl ⟨y, hy, rfl, rfl, by
          simp only [↓reduceIte]; exact y.follows_device ev (.inl hk)⟩
      · have hne : ev.key? ≠ some y.key := by
          rw [hk]; intro h; exact hky (Option.some.inj h).symm
        simp only [hky, ↓reduceIte]
        refine .inl ⟨y, hy, rfl, rfl, ?_⟩
        rw [opsFor_of_ne hk hne]; simp only [hne, ↓reduceIte]; exact .nil _

/-- A step that is not a start gives out no key; a start gives out at most one. -/
theorem step_nextKey (s : Session lim) (i : Input) :
    s.nextKey ≤ (s.step i).session.nextKey := by
  cases i with
  | request r =>
    simp only [step]
    rcases s.handle_cases r with ⟨_, h2, h3⟩ | ⟨id, spec, cfg, rfl, _, h3⟩ | ⟨e, he, hr, h3, _⟩
    · rw [h3, s.absent_session h2]; exact Nat.le_refl _
    · rw [h3]
      rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ | ⟨st0, _, _, _, _, h7, _⟩
      · rw [h4]; exact Nat.le_refl _
      · rw [h7]; exact Nat.le_succ _
    · rw [h3]; exact Nat.le_refl _
  | device ev =>
    simp only [step]
    rcases s.event_cases ev with ⟨r, rfl, h3⟩ | ⟨k, hk, hn, h3⟩ | ⟨e, he, hk, hc, h3⟩ <;> rw [h3]
    · exact Nat.le_refl _
    · exact Nat.le_of_eq (s.before_eq ev).2.1.symm
    · exact Nat.le_of_eq (s.before_eq ev).2.1.symm

/-- The device format of the session never changes. -/
theorem step_output (s : Session lim) (i : Input) :
    (s.step i).session.output = s.output := by
  cases i with
  | request r =>
    simp only [step]
    rcases s.handle_cases r with ⟨_, h2, h3⟩ | ⟨id, spec, cfg, rfl, _, h3⟩ | ⟨e, he, hr, h3, _⟩
    · rw [h3, s.absent_session h2]
    · rw [h3]
      rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ | ⟨st0, _, _, _, _, _, _, h8, _⟩
      · rw [h4]; rfl
      · exact h8
    · rw [h3]; rfl
  | device ev =>
    simp only [step]
    rcases s.event_cases ev with ⟨r, rfl, h3⟩ | ⟨k, hk, hn, h3⟩ | ⟨e, he, hk, hc, h3⟩ <;> rw [h3]
    · rfl
    · exact (s.before_eq ev).2.2.2
    · exact (s.before_eq ev).2.2.2

/-- No entry has the next key. -/
theorem findKey_nextKey (s : Session lim) {k : StreamKey} (h : s.nextKey ≤ k) :
    s.findKey k = none := by
  cases hf : s.findKey k with
  | none => rfl
  | some e =>
    obtain ⟨he, hk⟩ := findKey_some hf
    exact absurd hk (Nat.ne_of_lt (Nat.lt_of_lt_of_le (s.wf.keys_lt e he) h))

/-- Bytes come only for a key with an entry. -/
theorem pcm_of_findKey_none (s : Session lim) (i : Input) {k : StreamKey}
    (hk : i.key? = some k) (h : s.findKey k = none) : (s.step i).pcm = none := by
  cases i with
  | request r => cases hk
  | device ev =>
    simp only [step]
    rcases s.event_cases ev with ⟨r, rfl, h3⟩ | ⟨k, hk, hn, h3⟩ | ⟨e, he, hk', hc, h3⟩
    · rw [h3]; rfl
    · rw [h3]
    · rw [(s.before_eq ev).1] at he
      have e1 : k = e.key := Option.some.inj (hk.symm.trans hk')
      rw [e1, findKey_of_mem he] at h; cases h

namespace History

/-- What a session history says: every entry is a stream that was opened and then made the
operations recorded for its key, and the bytes recorded are those it handed out. Nothing is
recorded for keys not given out yet. -/
structure Traced (output : Option DeviceFormat) (h : History lim) : Prop where
  /-- Every entry has its past. -/
  entry : ∀ e ∈ h.session.entries, ∃ spec cfg st0,
    Stream.create lim spec cfg (output.getD spec.deviceFormat) = .ok st0 ∧
      let t := Stream.History.run { stream := st0 } (h.ops e.key)
      t.stream = e.stream ∧ t.sent = h.sent e.key
  /-- The next keys are fresh. -/
  fresh : ∀ k, h.session.nextKey ≤ k → h.ops k = [] ∧ h.sent k = []
  /-- The device format is that of the start. -/
  output : h.session.output = output

/-- Every input keeps the trace. -/
theorem Traced.step {output : Option DeviceFormat} {h : History lim} (t : Traced output h)
    (i : Input) : Traced output (h.step i) := by
  have hrun : ∀ (a : Stream.History lim) (xs ys : List Stream.Op),
      a.run (xs ++ ys) = (a.run xs).run ys := fun a xs ys => List.foldl_append
  refine ⟨?_, ?_, (h.session.step_output i).trans t.output⟩
  · intro x hx
    rcases h.session.step_entry i x hx with ⟨e, he, _, hk, hf⟩ |
      ⟨spec, cfg, st0, _, hk, hc, hst, hn⟩
    · obtain ⟨spec, cfg, st0, hc, h1, h2⟩ := t.entry e he
      refine ⟨spec, cfg, st0, hc, ?_⟩
      have ho : (h.step i).ops x.key = h.ops e.key ++ opsFor e i := by
        simp only [History.step, newOps, ← hk, findKey_of_mem he]
      obtain ⟨h3, h4⟩ := hf _ h1
      dsimp only
      rw [ho, hrun]
      refine ⟨h3, h4.trans ?_⟩
      simp only [History.step, ← hk, h2]
    · refine ⟨spec, cfg, st0, t.output ▸ hc, ?_⟩
      obtain ⟨f1, f2⟩ := t.fresh _ (Nat.le_refl _)
      have hnone := h.session.findKey_nextKey (Nat.le_refl _)
      have ho : (h.step i).ops x.key = firstOps h.session.lost := by
        simp only [History.step, newOps, hk, hnone, f1, hn, List.nil_append]
        simp
      have hs : (h.step i).sent x.key = [] := by
        simp only [History.step, hk, f2, List.nil_append]
        split
        · rename_i hki; rw [h.session.pcm_of_findKey_none i hki hnone]; rfl
        · rfl
      dsimp only
      rw [ho, hs, hst]
      cases h.session.lost <;> exact ⟨rfl, rfl⟩
  · intro k hk
    have hle := h.session.step_nextKey i
    replace hk : (h.session.step i).session.nextKey ≤ k := hk
    obtain ⟨f1, f2⟩ := t.fresh k (Nat.le_trans hle hk)
    have hnone := h.session.findKey_nextKey (Nat.le_trans hle hk)
    constructor
    · simp only [History.step, newOps, f1, hnone, List.nil_append]
      split
      · rename_i h1; exact absurd (Nat.le_antisymm hk (h1.1 ▸ hle)) h1.2
      · rfl
    · simp only [History.step, f2, List.nil_append]
      split
      · rename_i hki; rw [h.session.pcm_of_findKey_none i hki hnone]; rfl
      · rfl

/-- The link between the two histories: after any inputs, every stream of the session is a
stream of `Stream.History`, so its theorems (`Stream.History.faithful`) hold for it. -/
theorem traced (output : Option DeviceFormat) (is : List Input) :
    Traced output (run { session := empty lim output } is) := by
  have h0 : Traced output ({ session := empty lim output } : History lim) :=
    ⟨(by intro e he; cases he), fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  unfold run
  generalize ({ session := empty lim output } : History lim) = h at h0
  induction is generalizing h with
  | nil => exact h0
  | cons i is ih => exact ih _ (h0.step i)

end History

end Session

end LeanGtk.Audio
