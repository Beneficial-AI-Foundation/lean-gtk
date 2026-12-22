import LeanGtk.Audio.Session

/-!
# The null device, the capture device and the rig (Plan.md §4.15 M-1, M-8, M-10, M-11, §5.10)

The null device plays to nobody. It is what the sound session falls back to when there is no
sound server or the server is gone (`docs/sound-plan.md` §4.6), and what tests run against. It
is pure: its input is the actions of the session and "time advances by `d` nanoseconds"; its
output is events for the session.

**The device** (`Null.Device`) holds one `Line` for each open stream: a `FrameClock` at the
stream's rate. When time advances, a line asks for exactly the frames that became due, and the
clock carries the rest, so there is no drift however the time is cut. The sound is played, that
is thrown away, the moment it is handed over. Hence there is never anything buffered:

* `open` is answered with `started`, at once and always. This device does not fail.
* `drain` and `close` are answered with `closed`, at once and always, even for a key without a
  line, so a place in the session is never kept.
* `flush`, `cork` and `ready` need nothing. A held stream wants no time (below).

**Whose time runs** is for the caller to say; the clocks of the other streams stand still, and
they are asked for nothing. A driver names the streams that must be looked at (`wants`,
`Stream.wantsTick`): they have frames queued, or have just run out of them. The rig names those
to which time matters (`runs`, `Stream.wantsTime`): also a stream in a gap that has been counted,
so that a recording has the whole silence. Either way, with nothing playing time changes nothing.

**Ticks.** A line wants to be ticked when half its latency target is due, and only while its
stream must be looked at. `Device.nextTick` is the time until the first line gets there. A late
tick is harmless: the frames of the whole interval are due then. A stream that the app stops
feeding gets at most one more tick after its last frame: that one finds the gap and counts it.
Then none is asked for until the app writes again (M-10).

**Long pauses.** After a suspended process the time due can be hours. One advance asks each
stream for at most `lim.audioQueue` frames, which is all that a queue can hold, so no sound is
withheld or lost by the cap: what is left out is the silence after the end of the queue. The
clock counts the whole time. A demand counts at most one underrun, so a long pause counts as
one underrun and not as many. For the same reason underruns depend on how the time is cut,
while the frames played do not.

**The capture device** (`Null.Capture`) is the null device with a recorder beside it: for each
stream, the bytes the session handed over, in the device's format, up to a limit in bytes.
What does not fit is counted in `Track.missed`, and a track that has missed anything keeps
nothing more, so a track is always a prefix of what was sent.

**The rig** (`Null.Rig`) closes the loop between a session and the device: every request, event
and advance is carried through until neither side has anything left to say. Two rounds of
answers are always enough (`Rig.round_round`). The session loop of a driver uses it after the
loss of its device (`Rig.takeOver`), and `LeanGtk.Test.Audio` uses it for tests.
-/

namespace LeanGtk.Audio.Null

/-! ## The device -/

/-- One open stream on the null device. -/
structure Line where
  /-- The stream. -/
  key : StreamKey
  /-- Frames per second. -/
  rate : Nat
  /-- The frames after which the line wants a tick. -/
  period : Nat
  /-- The frames played so far, and the part of a frame carried. -/
  clock : FrameClock := {}
  /-- The part carried is less than a frame. -/
  wf : clock.WellFormed := by decide
  /-- A tick is worth a frame. -/
  period_pos : 0 < period

namespace Line

/-- The line of a new stream: its clock stands at zero. -/
def new (key : StreamKey) (spec : Spec) (latency : Nat) : Line :=
  { key, rate := spec.rate, period := max 1 (latency / 2), period_pos := by omega }

/-- The frames due after `d` more nanoseconds. -/
def due (l : Line) (d : Nat) : Nat := framesDue l.rate l.clock.rem d

/-- Let the clock run for `d` nanoseconds. -/
def advance (l : Line) (d : Nat) : Line :=
  { l with clock := l.clock.advance l.rate d, wf := l.clock.advance_wellFormed l.rate d }

/-- The least time after which the line wants a tick. -/
def wait (l : Line) : Nat := durationUntil l.rate l.clock.rem l.period

/-- Two advances are one advance of the sum. -/
theorem advance_advance (l : Line) (a b : Nat) :
    (l.advance a).advance b = l.advance (a + b) := by
  simp only [advance, FrameClock.advance_add]

/-- The frames due in two steps are the frames due at once. -/
theorem due_add (l : Line) (a b : Nat) : l.due (a + b) = l.due a + (l.advance a).due b :=
  framesDue_add _ _ _ _

/-- No time, nothing due. -/
theorem due_zero (l : Line) : l.due 0 = 0 := framesDue_zero _ l.wf

end Line

/-- The null device: its lines, one for each key. -/
structure Device where
  /-- The open streams. -/
  lines : List Line := []
  /-- One line for each key. -/
  nodup : (lines.map Line.key).Nodup := by simp

/-- A device without streams. -/
instance : Inhabited Device := ⟨{}⟩

namespace Device

/-- The line of a key. -/
def find (dev : Device) (k : StreamKey) : Option Line := dev.lines.find? fun l => l.key == k

/-- Remove the line of a key. -/
def drop (dev : Device) (k : StreamKey) : Device where
  lines := dev.lines.filter fun l => l.key != k
  nodup := (List.filter_sublist.map _).nodup dev.nodup

/-- Put a line in, in place of one with the same key. -/
def put (dev : Device) (l : Line) : Device where
  lines := (dev.drop l.key).lines ++ [l]
  nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨(dev.drop l.key).nodup, by simp, ?_⟩
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have h1 := (List.mem_filter.mp hx).2
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    simp [hab.trans hb] at h1

/-- Carry out one action of the session. -/
def act (dev : Device) : Action → Device
  | .open k _ spec latency _ => dev.put (.new k spec latency)
  | .drain k | .close k => dev.drop k
  | .cork _ _ | .flush _ | .ready _ => dev

/-- Carry out actions in order. -/
def perform (dev : Device) (acts : List Action) : Device := acts.foldl act dev

/-- What the device answers to an action: a stream starts at once, and ends at once. -/
def answer : Action → Option Event
  | .open k _ _ _ _ => some (.started k)
  | .drain k | .close k => some (.closed k)
  | .cork _ _ | .flush _ | .ready _ => none

/-- Let `d` nanoseconds pass for the streams that want time. -/
def advance (dev : Device) (wants : StreamKey → Bool) (d : Nat) : Device where
  lines := dev.lines.map fun l => if wants l.key then l.advance d else l
  nodup := by
    rw [List.map_map]
    have : (Line.key ∘ fun l : Line => if wants l.key then l.advance d else l) = Line.key := by
      funext l; simp only [Function.comp]; split <;> rfl
    rw [this]; exact dev.nodup

/-- What one line asks for after `d` nanoseconds: the frames due, at most `most`. -/
def demandOf (most : Nat) (wants : StreamKey → Bool) (d : Nat) (l : Line) : Option Event :=
  if wants l.key ∧ min (l.due d) most ≠ 0 then some (.demand l.key (min (l.due d) most)) else none

/-- What the device asks for after `d` nanoseconds. -/
def demands (dev : Device) (most : Nat) (wants : StreamKey → Bool) (d : Nat) : List Event :=
  dev.lines.filterMap (demandOf most wants d)

/-- The time until the device needs its next tick; `none` when no stream wants time. -/
def nextTick (dev : Device) (wants : StreamKey → Bool) : Option Nat :=
  ((dev.lines.filter fun l => wants l.key).map Line.wait).min?

end Device

/-! ## The recorder -/

/-- What was recorded of one stream. -/
structure Track where
  /-- The device's name of the stream. -/
  key : StreamKey
  /-- The app's name of the stream. -/
  id : StreamId
  /-- The format of the bytes. -/
  spec : Spec
  /-- The buffers kept, the newest first. -/
  chunks : List ByteArray := []
  /-- The bytes kept. -/
  size : Nat := 0
  /-- The bytes that did not fit. -/
  missed : Nat := 0

namespace Track

/-- The bytes kept, in order. -/
def bytes (t : Track) : ByteArray :=
  t.chunks.reverse.foldl (· ++ ·) (ByteArray.emptyWithCapacity t.size)

/-- Some sound did not fit. -/
def truncated (t : Track) : Bool := t.missed != 0

/-- Add a buffer, up to `limit` bytes in all. Of a buffer that does not fit, the whole frames
that do are kept; after that, nothing is. -/
def add (t : Track) (limit : Nat) (p : Pcm) : Track :=
  if t.missed = 0 ∧ t.size + p.bytes.size ≤ limit then
    { t with chunks := p.bytes :: t.chunks, size := t.size + p.bytes.size }
  else if t.missed = 0 then
    let q := (p.take (p.spec.framesOfBytes (limit - t.size))).bytes
    { t with chunks := q :: t.chunks, size := t.size + q.size
             missed := p.bytes.size - q.size }
  else { t with missed := t.missed + p.bytes.size }

/-- The sound kept, checked as whole frames within `lim.audioClip`. A truncated track is an
error, never a shorter sound. -/
def pcm (t : Track) (lim : Limits) : Result Pcm :=
  if t.truncated then .error (.limitExceeded .audioClip (t.size + t.missed) t.size)
  else Pcm.ofBytes lim .audioClip t.spec t.bytes

end Track

/-- The recorder of the capture device. A track is made when its stream first gets a
buffer. -/
structure Capture where
  /-- The most bytes kept of one stream. -/
  limit : Nat
  /-- The streams recorded, in the order they first played. -/
  tracks : List Track := []

namespace Capture

/-- The track of a key. -/
def find (c : Capture) (k : StreamKey) : Option Track := c.tracks.find? fun t => t.key == k

/-- Record a buffer handed over for a stream. -/
def record (c : Capture) (k : StreamKey) (id : StreamId) (p : Pcm) : Capture :=
  if (c.find k).isSome then
    { c with tracks := c.tracks.map fun t => if t.key == k then t.add c.limit p else t }
  else
    { c with tracks := c.tracks ++ [Track.add { key := k, id, spec := p.spec } c.limit p] }

end Capture

/-! ## The rig -/

/-- The key's stream must be looked at again: it has frames queued for a clocked device, or a gap
to be counted (`Stream.wantsTick`). A device that plays to nobody lets the clocks of these
streams run and no other. -/
def wants {lim : Limits} (s : Session lim) (k : StreamKey) : Bool :=
  match s.findKey k with
  | some e => e.stream.wantsTick
  | none => false

/-- Time is part of the sound of the key's stream: it has frames queued, or expects sound
(`Stream.wantsTime`). The clocks of these streams run in the rig, whose recording has the silence
of a gap too. -/
def runs {lim : Limits} (s : Session lim) (k : StreamKey) : Bool :=
  match s.findKey k with
  | some e => e.stream.wantsTime
  | none => false

/-- A session on the null device, or, with a recorder, on the capture device. -/
structure Rig (lim : Limits) where
  /-- The session. -/
  session : Session lim
  /-- The device. -/
  device : Device := {}
  /-- The recorder, if there is one. -/
  capture : Option Capture := none

/-- What the app and the log hear of a request. -/
structure Reply (lim : Limits) where
  /-- The rig after it. -/
  rig : Rig lim
  /-- The answer for the app: for `start`, `query` and `stop`. -/
  answer : Option Status := none
  /-- An error for the driver's log. -/
  log : Option Error := none

namespace Rig

variable {lim : Limits}

/-- Record what a step handed over for the stream of the event. -/
def record (r : Rig lim) (i : Input) (p : Option Pcm) : Option Capture :=
  match r.capture, i.key?, p with
  | some c, some k, some p => some (c.record k (((r.session.findKey k).map (·.id)).getD 0) p)
  | c, _, _ => c

/-- The rig after a step `st` of its session for the input `i`: what the step handed over is
recorded and its actions are carried out. With it, the answers of the device, which the
session has yet to hear. -/
def after (r : Rig lim) (i : Input) (st : Session.Step lim) : Rig lim × List Event :=
  ({ session := st.session, device := r.device.perform st.actions
     capture := r.record i st.pcm }, st.actions.filterMap Device.answer)

/-- One input of the session, and the answers of the device. -/
def input (r : Rig lim) (i : Input) : Rig lim × List Event := r.after i (r.session.step i)

/-- Give events to the session in order, and collect the answers of the device. -/
def round (r : Rig lim) (evs : List Event) : Rig lim × List Event :=
  evs.foldl (fun x ev => ((x.1.input (.device ev)).1, x.2 ++ (x.1.input (.device ev)).2)) (r, [])

/-- Give the session the answers of the device, and the answers to what it does then. Nothing
is left after these two rounds (`round_round`). -/
def settle (x : Rig lim × List Event) : Rig lim :=
  let y := x.1.round x.2
  (y.1.round y.2).1

/-- One request of the app, carried through. -/
def request (r : Rig lim) (q : Request) : Reply lim :=
  let st := r.session.step (.request q)
  { rig := settle (r.after (.request q) st), answer := st.answer, log := st.log }

/-- One event from outside, carried through: the loss of a real device, or the demands of a
schedule. -/
def event (r : Rig lim) (ev : Event) : Rig lim := settle (r.input (.device ev))

/-- Let `d` nanoseconds pass: the clocks of the streams to which time matters run, and each of these
streams is asked for the frames due, at most `lim.audioQueue`. -/
def advance (r : Rig lim) (d : Nat) : Rig lim :=
  (r.device.demands lim.audioQueue (runs r.session) d).foldl event
    { r with device := r.device.advance (runs r.session) d }

/-- The time until the rig needs its next tick, counted from the last advance; `none` when no
frame is queued and every gap is counted (M-10). -/
def nextTick (r : Rig lim) : Option Nat := r.device.nextTick (wants r.session)

/-- A rig without streams. With `limit`, it records at most that many bytes of each stream. -/
def start (lim : Limits) (output : Option DeviceFormat := none) (limit : Option Nat := none) :
    Rig lim :=
  { session := .empty lim output, capture := limit.map ({ limit := · }) }

/-- The null device takes over a session whose device is gone, or was never there. Every open
stream goes on, with the reason in its status. -/
def takeOver (s : Session lim) (reason : String) : Rig lim :=
  event { session := s } (.lost reason)

/-- One thing that happens to a rig. -/
inductive Op where
  /-- The app asks. -/
  | request (q : Request)
  /-- An event from outside. -/
  | event (ev : Event)
  /-- Time passes, in nanoseconds. -/
  | advance (d : Nat)

/-- Do one thing; the answer for the app is dropped. -/
def step (r : Rig lim) : Op → Rig lim
  | .request q => (r.request q).rig
  | .event ev => r.event ev
  | .advance d => r.advance d

/-- Do things in order. -/
def run (r : Rig lim) (ops : List Op) : Rig lim := ops.foldl step r

end Rig

/-! ## Laws of the device -/

namespace Device

/-- The device after an action, seen from one key. -/
theorem find_drop (dev : Device) (k' k : StreamKey) :
    (dev.drop k').find k = if k' = k then none else dev.find k := by
  unfold find drop
  dsimp only
  rw [List.find?_filter]
  split
  · rename_i h; subst h
    rw [List.find?_eq_none]
    intro l _; simp
  · rename_i h
    congr 1
    funext l
    by_cases hl : l.key = k
    · simp [hl, Ne.symm h]
    · simp [hl]

/-- The device after a line was put in, seen from one key. -/
theorem find_put (dev : Device) (l : Line) (k : StreamKey) :
    (dev.put l).find k = if l.key = k then some l else dev.find k := by
  have h := dev.find_drop l.key k
  unfold find at h ⊢
  unfold put
  dsimp only
  rw [List.find?_append, h]
  by_cases hl : l.key = k <;> simp [hl]

/-- A line found is a line of the device with that key. -/
theorem find_some {dev : Device} {k : StreamKey} {l : Line} (h : dev.find k = some l) :
    l ∈ dev.lines ∧ l.key = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Every line is found by its key. -/
theorem find_of_mem {dev : Device} {l : Line} (h : l ∈ dev.lines) : dev.find l.key = some l := by
  have hn := dev.nodup
  unfold find
  generalize dev.lines = ls at h hn
  induction ls with
  | nil => cases h
  | cons x ls ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have : x.key ≠ l.key := fun e => hn.1 (e ▸ List.mem_map_of_mem h)
      simp [this, ih h hn.2]

/-- Time does not open or close lines. -/
theorem find_advance (dev : Device) (w : StreamKey → Bool) (d : Nat) (k : StreamKey) :
    (dev.advance w d).find k =
      (dev.find k).map fun l => if w k then l.advance d else l := by
  unfold find advance
  dsimp only
  generalize dev.lines = ls
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    have hk : (if w x.key then x.advance d else x).key = x.key := by split <;> rfl
    rw [List.map_cons, List.find?_cons, List.find?_cons, hk]
    by_cases h : x.key = k
    · simp [h]
    · simp [beq_eq_false_iff_ne.mpr h, ih]

/-- Actions about other keys do not touch a line. -/
theorem find_perform_of_ne (dev : Device) {acts : List Action} {k : StreamKey}
    (h : ∀ a ∈ acts, a.key ≠ k) : (dev.perform acts).find k = dev.find k := by
  unfold perform
  induction acts generalizing dev with
  | nil => rfl
  | cons a acts ih =>
    rw [List.foldl_cons, ih _ fun b hb => h b (List.mem_cons_of_mem _ hb)]
    have ha := h a List.mem_cons_self
    cases a with
    | «open» k' _ _ _ _ =>
      have ha : k' ≠ k := ha
      simp [act, find_put, Line.new, ha]
    | drain k' => have ha : k' ≠ k := ha; simp [act, find_drop, ha]
    | close k' => have ha : k' ≠ k := ha; simp [act, find_drop, ha]
    | _ => rfl

/-- What an action does to the rate of a key's line; `none` is no line. -/
def rateAfter (k : StreamKey) (o : Option Nat) : Action → Option Nat
  | .open k' _ spec _ _ => if k' = k then some spec.rate else o
  | .drain k' | .close k' => if k' = k then none else o
  | _ => o

/-- The rates of the lines after some actions. -/
theorem rate_perform (dev : Device) (acts : List Action) (k : StreamKey) :
    ((dev.perform acts).find k).map (·.rate) =
      acts.foldl (rateAfter k) ((dev.find k).map (·.rate)) := by
  unfold perform
  induction acts generalizing dev with
  | nil => rfl
  | cons a acts ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    cases a with
    | «open» k' _ _ _ _ =>
      simp only [act, find_put, rateAfter, Line.new]; split <;> rfl
    | drain k' => simp only [act, find_drop, rateAfter]; split <;> rfl
    | close k' => simp only [act, find_drop, rateAfter]; split <;> rfl
    | _ => rfl

/-- Actions that leave a rate alone, one by one, leave it alone together. -/
theorem foldl_rateAfter_fixed {k : StreamKey} {o : Option Nat} {acts : List Action}
    (h : ∀ a ∈ acts, rateAfter k o a = o) : acts.foldl (rateAfter k) o = o := by
  induction acts with
  | nil => rfl
  | cons a acts ih =>
    rw [List.foldl_cons, h a List.mem_cons_self]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- An action about another key leaves a rate alone. -/
theorem rateAfter_of_ne {k : StreamKey} {o : Option Nat} {a : Action} (h : a.key ≠ k) :
    rateAfter k o a = o := by
  cases a <;> simp_all [rateAfter, Action.key]

/-- An answer is about the key of the action. -/
theorem key_answer {a : Action} {ev : Event} (h : answer a = some ev) :
    ev.key? = some a.key ∧ (ev = .started a.key ∨ ev = .closed a.key) := by
  cases a <;> simp_all [answer, Event.key?, Action.key] <;> subst h <;> simp

end Device

/-! ## The device holds what the session has open -/

section Holds

open Session

variable {lim : Limits}

/-- The rate of the open stream of a key; `none` when there is none. -/
def openRate (s : Session lim) (k : StreamKey) : Option Nat :=
  (s.findKey k).bind fun e => if e.stream.isClosed then none else some e.stream.spec.rate

/-- `openRate` by the entries. -/
theorem openRate_eq_some {s : Session lim} {k : StreamKey} {ρ : Nat} :
    openRate s k = some ρ ↔ ∃ e ∈ s.entries, e.key = k ∧ e.stream.isClosed = false ∧
      e.stream.spec.rate = ρ := by
  unfold openRate
  constructor
  · intro h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h1, h2⟩ := findKey_some he
    split at h
    · cases h
    · rename_i hc; exact ⟨e, h1, h2, by simpa using hc, Option.some.inj h⟩
  · rintro ⟨e, he, rfl, hc, rfl⟩
    rw [findKey_of_mem he]; simp [hc]

/-- The key of a changed entry finds the entry changed. -/
theorem findKey_apply_self {s : Session lim} {e : Entry lim} (he : e ∈ s.entries) (c : Change lim)
    (hc : e.stream.isClosed = true → c.stream.isClosed = true) :
    (s.apply e he c hc).session.findKey e.key =
      some { e with stream := c.stream, fault := c.fault } :=
  findKey_of_mem (s := (s.apply e he c hc).session) (mem_setEntry_self _ _ he)

/-- The other keys find what they found. -/
theorem findKey_apply_of_ne {s : Session lim} {e : Entry lim} (he : e ∈ s.entries)
    (c : Change lim) (hc : e.stream.isClosed = true → c.stream.isClosed = true)
    {k : StreamKey} (hk : e.key ≠ k) :
    (s.apply e he c hc).session.findKey k = s.findKey k := by
  cases h : s.findKey k with
  | some x =>
    obtain ⟨hx, rfl⟩ := findKey_some h
    exact findKey_of_mem (s := (s.apply e he c hc).session)
      (mem_setEntry_of_ne _ _ hx (Ne.symm hk))
  | none =>
    cases h' : (s.apply e he c hc).session.findKey k with
    | none => rfl
    | some y =>
      obtain ⟨hy, hyk⟩ := findKey_some h'
      obtain ⟨x, hx, rfl⟩ := mem_setEntry hy
      have hxk : x.key = k := by rw [← hyk]; split <;> rfl
      rw [← hxk, findKey_of_mem hx] at h
      cases h

/-- An event for another key does not change what a key finds. -/
theorem findKey_event_of_ne (s : Session lim) {ev : Event} {k' k : StreamKey}
    (hk : ev.key? = some k') (h : k' ≠ k) : (s.event ev).session.findKey k = s.findKey k := by
  have hb : (s.before ev).findKey k = s.findKey k := by
    unfold findKey; rw [(s.before_eq ev).1]
  rcases s.event_cases ev with ⟨r, rfl, _⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, hke, hc, h3⟩
  · cases hk
  · rw [h3]; exact hb
  · rw [h3]
    have : e.key = k' := Option.some.inj (hke.symm.trans hk)
    exact (findKey_apply_of_ne he _ hc (this ▸ h)).trans hb

/-- The actions of an event for one key are about that key. -/
theorem key_actions_event (s : Session lim) {ev : Event} {k : StreamKey}
    (hk : ev.key? = some k) : ∀ a ∈ (s.event ev).actions, a.key = k := by
  intro a ha
  rcases s.event_cases ev with ⟨r, rfl, _⟩ | ⟨_, _, _, h3⟩ | ⟨x, hx, hkx, hc, h3⟩
  · cases hk
  · rw [h3] at ha; cases ha
  · rw [h3] at ha
    exact ((tells_device x ev).own a ha).trans (Option.some.inj (hkx.symm.trans hk))

/-- The rate of an entry while it is open. -/
def rateOf (st : Stream lim) : Option Nat := if st.isClosed then none else some st.spec.rate

/-- `readyFor` moves no line. -/
theorem foldl_readyFor (k k' : StreamKey) (o : Option Nat) (st : Stream lim) :
    (readyFor k' st).foldl (Device.rateAfter k) o = o := by
  unfold readyFor; split <;> rfl

/-- Describing a stream opens its line. -/
theorem foldl_describe (e : Entry lim) (o : Option Nat) :
    (describe e).foldl (Device.rateAfter e.key) o = some e.stream.spec.rate := by
  unfold describe
  rw [List.foldl_cons, List.foldl_append, foldl_readyFor]
  simp only [Device.rateAfter, ↓reduceIte]
  split <;> rfl

/-- The actions of a request open and close the line of its entry as the entry does. -/
theorem rate_request (e : Entry lim) (tail : Bool) (r : Request) (hr : r.id = e.id) :
    rateOf (e.request tail r).stream =
      (e.request tail r).actions.foldl (Device.rateAfter e.key) (rateOf e.stream) := by
  have hspec : (e.request tail r).stream.spec = e.stream.spec := by
    rw [← ((e.follows_request tail r hr) { stream := e.stream } rfl).1]
    exact (Stream.History.run_config _ _).1
  have hopen : (e.request tail r).stream.isClosed = e.stream.isClosed →
      rateOf (e.request tail r).stream = rateOf e.stream := by
    intro h; unfold rateOf; rw [h, hspec]
  cases r with
  | start _ _ _ => rfl
  | query _ => rfl
  | gain _ _ => rfl
  | write _ b =>
    refine (hopen ?_).trans ?_
    · simp only [Entry.request]
      split
      · rename_i st hw
        have hl := (Stream.write_eq_ok hw).1
        rw [isClosed_write hw]; simp [Stream.isClosed, hl]
      · rfl
    · simp only [Entry.request]
      split
      · rw [foldl_readyFor]
      · rfl
  | pause _ p =>
    refine (hopen rfl).trans ?_
    simp only [Entry.request]
    split
    · rfl
    · rw [List.foldl_cons, foldl_readyFor]; rfl
  | flush _ =>
    simp only [Entry.request] at hopen ⊢
    by_cases h1 : e.stream.isClosed = true
    · have h2 : e.stream.flush.isClosed = true :=
        (e.follows_request tail _ hr).closed h1
      simp [rateOf, h1, h2]
    · by_cases h2 : e.stream.flush.isClosed = true
      · simp [rateOf, h1, h2, Device.rateAfter]
      · rw [hopen (by simp_all)]
        simp [h1, h2, Device.rateAfter]
  | stop _ d =>
    simp only [Entry.request] at hopen ⊢
    by_cases h1 : e.stream.isClosed = true
    · have h2 : (e.stream.stop d).isClosed = true := (e.follows_request tail _ hr).closed h1
      simp only [rateOf, h1, h2, ↓reduceIte]
      split <;> simp [Device.rateAfter]
    · by_cases h2 : (e.stream.stop d).isClosed = true
      · simp only [rateOf, h1, h2, Bool.false_eq_true, ↓reduceIte]
        split <;> simp [Device.rateAfter]
      · rw [hopen (by simp_all)]
        simp [h1, h2]

/-- A failure opens the line of an open entry again, at the same rate. -/
theorem rate_fail (e : Entry lim) (reason : String) :
    rateOf (e.fail reason).stream = rateOf e.stream ∧
      ∀ k, ∀ a ∈ (e.fail reason).actions,
        Device.rateAfter k (rateOf e.stream) a = rateOf e.stream := by
  unfold Entry.fail
  split
  · exact ⟨rfl, nofun⟩
  · rename_i hc
    refine ⟨rfl, ?_⟩
    intro k a ha
    simp only [describe, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · simp only [Device.rateAfter, rateOf, hc]; split <;> rfl
    · split at ha
      · rw [List.mem_singleton.mp ha]; rfl
      · cases ha
    · unfold readyFor at ha
      split at ha
      · rw [List.mem_singleton.mp ha]; rfl
      · cases ha

/-- `drained` closes the line of an entry that ended. -/
theorem foldl_drained (e : Entry lim) (st : Stream lim) (hs : st.spec = e.stream.spec)
    (hc : e.stream.isClosed = true → st.isClosed = true) :
    rateOf st = (drained e st).foldl (Device.rateAfter e.key) (rateOf e.stream) := by
  unfold drained rateOf
  rw [hs]
  cases h1 : e.stream.isClosed <;> cases h2 : st.isClosed <;>
    simp_all [Device.rateAfter]

/-- The actions of an event open and close the line of its entry as the entry does. -/
theorem rate_device (e : Entry lim) (ev : Event) (hk : ev.key? = some e.key) :
    rateOf (e.device ev).stream =
      (e.device ev).actions.foldl (Device.rateAfter e.key) (rateOf e.stream) := by
  have hf := e.follows_device ev (.inl hk)
  have hspec : (e.device ev).stream.spec = e.stream.spec := by
    rw [← (hf { stream := e.stream } rfl).1]
    exact (Stream.History.run_config _ _).1
  have fail : ∀ reason, rateOf (e.fail reason).stream =
      (e.fail reason).actions.foldl (Device.rateAfter e.key) (rateOf e.stream) := by
    intro reason
    obtain ⟨h1, h2⟩ := rate_fail e reason
    rw [h1, Device.foldl_rateAfter_fixed fun a ha => h2 e.key a ha]
  cases ev with
  | failed _ r => exact fail r
  | lost r => exact fail r
  | closed _ => exact fail _
  | started _ => simp only [Entry.device, foldl_readyFor]; rfl
  | underflow _ =>
    simp only [Entry.device, Stream.deviceUnderflow]
    split <;> rfl
  | take _ c => exact foldl_drained e _ hspec hf.closed
  | demand _ n =>
    have hcl := hf.closed
    simp only [Entry.device] at hspec hcl ⊢
    split
    · rename_i p st h
      rw [h] at hspec hcl
      exact foldl_drained e st hspec hcl
    · rfl

/-- One step of a session opens and closes lines exactly as it opens and closes streams. -/
theorem openRate_step (s : Session lim) (i : Input) (k : StreamKey) :
    openRate (s.step i).session k =
      (s.step i).actions.foldl (Device.rateAfter k) (openRate s k) := by
  have change : ∀ (s' : Session lim) (e : Entry lim) (he : e ∈ s'.entries) (c : Change lim)
      (hc : e.stream.isClosed = true → c.stream.isClosed = true),
      (∀ a ∈ c.actions, a.key = e.key) →
      rateOf c.stream = c.actions.foldl (Device.rateAfter e.key) (rateOf e.stream) →
      openRate (s'.apply e he c hc).session k =
        (s'.apply e he c hc).actions.foldl (Device.rateAfter k) (openRate s' k) := by
    intro s' e he c hc ho hr
    by_cases hk : e.key = k
    · subst hk
      unfold openRate
      rw [findKey_apply_self, findKey_of_mem he]
      exact hr
    · unfold openRate
      rw [findKey_apply_of_ne he c hc hk]
      exact (Device.foldl_rateAfter_fixed fun a ha =>
        Device.rateAfter_of_ne (by rw [ho a ha]; exact hk)).symm
  cases i with
  | request r =>
    simp only [step]
    rcases s.handle_cases r with ⟨_, h2, h3⟩ | ⟨id, spec, cfg, rfl, hold, h3⟩ |
      ⟨e, he, hr, h3, _⟩
    · rw [h3, s.absent_session h2]
      cases r with
      | start a b c => exact absurd rfl (h2 a b c)
      | _ => rfl
    · rw [h3]
      rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ |
        ⟨st0, _, hcr, h6, _, _, _, _, _, _, h8, _⟩
      · rw [h4]; rfl
      · rw [h8]
        by_cases hk : s.nextKey = k
        · subst hk
          have hst : (onDevice s.lost st0).isClosed = false := by
            have : st0.isClosed = false := by
              unfold Stream.create at hcr
              split at hcr
              · dsimp only at hcr
                split at hcr
                · cases hcr
                · split at hcr
                  · split at hcr
                    · cases hcr
                    · rw [← Except.ok.inj hcr]; rfl
                  · cases hcr
              · split at hcr <;> cases hcr
            unfold onDevice; split <;> exact this
          rw [foldl_describe
            ({ id, key := s.nextKey, stream := onDevice s.lost st0 } : Entry lim)]
          refine openRate_eq_some.mpr ⟨_, ?_, rfl, hst, rfl⟩
          rw [h6]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · rw [Device.foldl_rateAfter_fixed fun a ha =>
            Device.rateAfter_of_ne (by rw [key_describe a ha]; exact hk)]
          have hiff : ∀ e : Entry lim, e.stream.isClosed = false → e.key = k →
              (e ∈ (s.openStream id spec cfg).session.entries ↔ e ∈ s.entries) := by
            intro e hc hek
            rw [h6, List.mem_append, List.mem_singleton]
            constructor
            · rintro (h | rfl)
              · exact (makeRoom_sublist _ _).subset h
              · exact absurd hek hk
            · intro he
              have hne : e.id ≠ id := fun h => by rw [hold e he h] at hc; cases hc
              have hf : e ∈ s.entries.filter fun e => e.id != id :=
                List.mem_filter.mpr ⟨he, by simpa using hne⟩
              refine .inl ?_
              unfold makeRoom
              dsimp only
              split
              · exact hf
              · exact (List.mem_eraseP_of_neg (by simp [hc])).mpr hf
          apply Option.ext
          intro ρ
          rw [openRate_eq_some, openRate_eq_some]
          constructor
          · rintro ⟨e, he, h1, h2, h3⟩
            exact ⟨e, (hiff e h2 h1).mp he, h1, h2, h3⟩
          · rintro ⟨e, he, h1, h2, h3⟩
            exact ⟨e, (hiff e h2 h1).mpr he, h1, h2, h3⟩
    · rw [h3]
      exact change s e he _ _ (tells_request e _ r).own (rate_request e _ r hr)
  | device ev =>
    simp only [step]
    rcases s.event_cases ev with ⟨r, rfl, h3⟩ | ⟨k', hk, hn, h3⟩ | ⟨e, he, hk, hc, h3⟩
    · rw [h3]
      have hsame : openRate (s.loseDevice r).session k = openRate s k := by
        apply Option.ext
        intro ρ
        rw [openRate_eq_some, openRate_eq_some]
        have hf : ∀ e : Entry lim, (e.fail r).stream.spec = e.stream.spec := by
          intro e; unfold Entry.fail; split <;> rfl
        constructor
        · rintro ⟨x, hx, h1, h2, h3⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          exact ⟨e, he, h1, (isClosed_fail e r).symm.trans h2, by rw [← h3]; exact
            (congrArg Spec.rate (hf e)).symm⟩
        · rintro ⟨e, he, h1, h2, h3⟩
          exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, h1, (isClosed_fail e r).trans h2, by
            rw [← h3]; exact congrArg Spec.rate (hf e)⟩
      rw [hsame]
      refine (Device.foldl_rateAfter_fixed fun a ha => ?_).symm
      obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
      by_cases hk : e.key = k
      · subst hk
        have : openRate s e.key = rateOf e.stream := by
          unfold openRate; rw [findKey_of_mem he]; rfl
        rw [this]; exact (rate_fail e r).2 e.key a ha
      · exact Device.rateAfter_of_ne (by rw [(tells_fail e r).own a ha]; exact hk)
    · rw [h3]
      unfold openRate findKey
      rw [(s.before_eq ev).1]; rfl
    · rw [h3, change _ e he _ hc (tells_device e ev).own (rate_device e ev hk)]
      unfold openRate findKey
      rw [(s.before_eq ev).1]

end Holds

/-! ## Laws of the rig -/

namespace Rig

open Session

variable {lim : Limits}

/-- A round is its first event and then the rest. -/
theorem round_cons (r : Rig lim) (ev : Event) (evs : List Event) :
    r.round (ev :: evs) =
      (((r.input (.device ev)).1.round evs).1,
        (r.input (.device ev)).2 ++ ((r.input (.device ev)).1.round evs).2) := by
  have h : ∀ (es : List Event) (q : Rig lim) (out : List Event),
      es.foldl (fun x ev => ((x.1.input (.device ev)).1, x.2 ++ (x.1.input (.device ev)).2))
        (q, out) = ((q.round es).1, out ++ (q.round es).2) := by
    intro es
    induction es with
    | nil => intro q out; simp [round]
    | cons e es ih =>
      intro q out
      unfold round
      rw [List.foldl_cons, List.foldl_cons, ih, ih _ ([] ++ _)]
      simp [List.append_assoc]
  conv => lhs; unfold round
  rw [List.foldl_cons, h]
  simp

/-- What every event keeps, a round keeps. -/
theorem round_keeps {P : Rig lim → Prop}
    (hP : ∀ r ev, P r → P (r.input (.device ev)).1) {r : Rig lim} (h : P r)
    (evs : List Event) : P (r.round evs).1 := by
  induction evs generalizing r with
  | nil => exact h
  | cons ev evs ih => rw [round_cons]; exact ih (hP r ev h)

/-- What every event keeps, carrying the answers through keeps. -/
theorem settle_keeps {P : Rig lim → Prop}
    (hP : ∀ r ev, P r → P (r.input (.device ev)).1) {x : Rig lim × List Event} (h : P x.1) :
    P (settle x) :=
  round_keeps hP (round_keeps hP h _) _

/-- What every input and the running of the clocks keep, a step keeps. -/
theorem step_keeps {P : Rig lim → Prop} (hP : ∀ r i, P r → P (r.input i).1)
    (hA : ∀ (r : Rig lim) w d, P r → P { r with device := r.device.advance w d })
    {r : Rig lim} (h : P r) (op : Op) : P (r.step op) := by
  have hE : ∀ r ev, P r → P (r.input (.device ev)).1 := fun r ev => hP r (.device ev)
  cases op with
  | request q => exact settle_keeps hE (hP r (.request q) h)
  | event ev => exact settle_keeps hE (hE r ev h)
  | advance d =>
    unfold step advance
    dsimp only
    generalize r.device.demands _ _ _ = evs
    replace h := hA r (runs r.session) d h
    generalize ({ r with device := _ } : Rig lim) = q at h
    induction evs generalizing q with
    | nil => exact h
    | cons ev evs ih => exact ih _ (settle_keeps hE (hE q ev h))

/-- The same for a run. -/
theorem run_keeps {P : Rig lim → Prop} (hP : ∀ r i, P r → P (r.input i).1)
    (hA : ∀ (r : Rig lim) w d, P r → P { r with device := r.device.advance w d })
    {r : Rig lim} (h : P r) (ops : List Op) : P (r.run ops) := by
  unfold run
  induction ops generalizing r with
  | nil => exact h
  | cons op ops ih => exact ih (step_keeps hP hA h op)

/-! ### Two rounds are enough -/

/-- The device only ever answers that a stream has started or has ended. -/
theorem answers_input (r : Rig lim) (i : Input) :
    ∀ ev ∈ (r.input i).2, ∃ k, ev = .started k ∨ ev = .closed k := by
  intro ev hev
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hev
  exact ⟨a.key, (Device.key_answer ha).2⟩

/-- A stream that starts has nothing to say that needs an answer. -/
theorem answers_started (r : Rig lim) (k : StreamKey) :
    (r.input (.device (.started k))).2 = [] := by
  show (r.session.event (.started k)).actions.filterMap Device.answer = []
  rcases r.session.event_cases (.started k) with ⟨_, h, _⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, _, hc, h3⟩
  · cases h
  · rw [h3]; rfl
  · rw [h3]
    show (readyFor e.key e.stream.deviceStarted).filterMap Device.answer = []
    unfold readyFor; split <;> rfl

/-- A stream that the device ends can only start again. -/
theorem answers_closed (r : Rig lim) (k : StreamKey) :
    ∀ ev ∈ (r.input (.device (.closed k))).2, ∃ k, ev = .started k := by
  show ∀ ev ∈ (r.session.event (.closed k)).actions.filterMap Device.answer, _
  rcases r.session.event_cases (.closed k) with ⟨_, h, _⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, _, hc, h3⟩
  · cases h
  · rw [h3]; nofun
  · rw [h3]
    intro ev hev
    obtain ⟨a, ha, hans⟩ := List.mem_filterMap.mp hev
    replace ha : a ∈ (e.fail closedByDevice).actions := ha
    unfold Entry.fail at ha
    split at ha
    · cases ha
    · simp only [describe, readyFor, List.mem_cons, List.mem_append] at ha
      rcases ha with rfl | ha | ha
      · exact ⟨_, (Option.some.inj hans).symm⟩
      · split at ha
        · rw [List.mem_singleton.mp ha] at hans; cases hans
        · cases ha
      · split at ha
        · rw [List.mem_singleton.mp ha] at hans; cases hans
        · cases ha

/-- After streams that start, nothing is left to answer. -/
theorem round_started (r : Rig lim) (evs : List Event) (h : ∀ ev ∈ evs, ∃ k, ev = .started k) :
    (r.round evs).2 = [] := by
  induction evs generalizing r with
  | nil => rfl
  | cons ev evs ih =>
    obtain ⟨k, rfl⟩ := h _ List.mem_cons_self
    rw [round_cons, answers_started]
    exact ih _ fun ev hev => h ev (List.mem_cons_of_mem _ hev)

/-- After streams that start or end, streams can only start. -/
theorem round_answers (r : Rig lim) (evs : List Event)
    (h : ∀ ev ∈ evs, ∃ k, ev = .started k ∨ ev = .closed k) :
    ∀ ev ∈ (r.round evs).2, ∃ k, ev = .started k := by
  induction evs generalizing r with
  | nil => nofun
  | cons ev evs ih =>
    rw [round_cons]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨k, rfl | rfl⟩ := h _ List.mem_cons_self
      · rw [answers_started] at hx; cases hx
      · exact answers_closed r k x hx
    · exact ih _ (fun ev hev => h ev (List.mem_cons_of_mem _ hev)) x hx

/-- Two rounds of answers are always enough: after any input to any rig, the device has
nothing more to say. -/
theorem round_round (r : Rig lim) (i : Input) :
    let y := (r.input i).1.round (r.input i).2
    (y.1.round y.2).2 = [] :=
  round_started _ _ (round_answers _ _ (answers_input r i))

/-! ### The device and the session agree -/

/-- The device has a line exactly for the open streams of the session, at their rates. -/
def Holds (r : Rig lim) : Prop :=
  ∀ k, (r.device.find k).map (·.rate) = openRate r.session k

/-- Every input keeps the agreement. -/
theorem Holds.input {r : Rig lim} (h : Holds r) (i : Input) : Holds (r.input i).1 := by
  intro k
  show ((r.device.perform (r.session.step i).actions).find k).map _ =
    openRate (r.session.step i).session k
  rw [Device.rate_perform, h k, openRate_step]

/-- Time keeps the agreement. -/
theorem Holds.advance {r : Rig lim} (h : Holds r) (w : StreamKey → Bool) (d : Nat) :
    Holds { r with device := r.device.advance w d } := by
  intro k
  rw [← h k]
  show ((r.device.advance w d).find k).map _ = _
  rw [Device.find_advance, Option.map_map]
  congr 1
  funext l
  simp only [Function.comp]
  split <;> rfl

/-- The agreement holds in every rig that comes from a fresh one. -/
theorem holds_run (output : Option DeviceFormat) (limit : Option Nat) (ops : List Op) :
    Holds ((start lim output limit).run ops) :=
  run_keeps (P := Holds) (fun _ i h => h.input i) (fun _ w d h => h.advance w d)
    (fun _ => rfl) ops

/-- An open stream has its line. -/
theorem Holds.line {r : Rig lim} (h : Holds r) {e : Entry lim} (he : e ∈ r.session.entries)
    (hc : e.stream.isClosed = false) :
    ∃ l, r.device.find e.key = some l ∧ l.rate = e.stream.spec.rate := by
  have := (h e.key).trans (openRate_eq_some.mpr ⟨e, he, rfl, hc, rfl⟩)
  exact Option.map_eq_some_iff.mp this

/-- The device holds at most as many streams as the session may have. -/
theorem Holds.length_le {r : Rig lim} (h : Holds r) :
    r.device.lines.length ≤ lim.audioStreams := by
  have hsub : ∀ k ∈ r.device.lines.map Line.key, k ∈
      (r.session.entries.filter fun e => !e.stream.isClosed).map Entry.key := by
    intro k hk
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
    have h1 := h l.key
    rw [Device.find_of_mem hl] at h1
    obtain ⟨e, he, hk, hc, _⟩ := openRate_eq_some.mp h1.symm
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hc]⟩, hk⟩
  have h1 := r.device.nodup.length_le_of_subset hsub
  have h2 := r.session.wf.devices
  rw [List.length_map, List.length_map] at h1
  unfold openCount at h2
  rw [List.countP_eq_length_filter] at h2
  omega

/-- No stream is left waiting for its end: after an input, every leaving stream was leaving
before, and its end was not reported by this input, or the device reports its end now. -/
theorem leaving_input (r : Rig lim) (i : Input) (k : StreamKey)
    (hk : k ∈ (r.input i).1.session.leaving) :
    (k ∈ r.session.leaving ∧ i ≠ .device (.closed k)) ∨ .closed k ∈ (r.input i).2 := by
  replace hk : k ∈ (r.session.step i).session.leaving := hk
  by_cases hold : k ∈ r.session.leaving
  · refine .inl ⟨hold, ?_⟩
    rintro rfl
    have hb : k ∉ (r.session.before (.closed k)).leaving := by
      intro h; have := (List.mem_filter.mp h).2; simp at this
    simp only [Session.step] at hk
    rcases r.session.event_cases (.closed k) with ⟨_, h, _⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, _, hc, h3⟩
    · cases h
    · rw [h3] at hk; exact hb hk
    · rw [h3] at hk
      replace hk : k ∈ leavingAfter (r.session.before (.closed k)).leaving e
        (e.fail closedByDevice).stream := hk
      unfold leavingAfter at hk
      rw [isClosed_fail] at hk
      split at hk
      · rename_i h; exact absurd (h.1.symm.trans h.2) nofun
      · exact hb hk
  · refine .inr (List.mem_filterMap.mpr ?_)
    rcases (r.session.told_step i k).1 hk hold with h | h
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩

/-- The same for a round: `Q` holds of the keys whose end is reported later. -/
theorem leaving_round (r : Rig lim) (evs : List Event) (Q : StreamKey → Prop)
    (h : ∀ k ∈ r.session.leaving, .closed k ∈ evs ∨ Q k) :
    ∀ k ∈ (r.round evs).1.session.leaving, .closed k ∈ (r.round evs).2 ∨ Q k := by
  induction evs generalizing r Q with
  | nil =>
    intro k hk
    rcases h k hk with h | h
    · cases h
    · exact .inr h
  | cons ev evs ih =>
    rw [round_cons]
    intro k hk
    have := ih (r.input (.device ev)).1 (fun k => .closed k ∈ (r.input (.device ev)).2 ∨ Q k)
      (by
        intro k hk
        rcases leaving_input r _ k hk with ⟨h1, h2⟩ | h1
        · rcases h k h1 with h3 | h3
          · rcases List.mem_cons.mp h3 with h3 | h3
            · exact absurd (by rw [h3]) h2
            · exact .inl h3
          · exact .inr (.inr h3)
        · exact .inr (.inl h1)) k hk
    rcases this with h1 | h1 | h1
    · exact .inl (List.mem_append_right _ h1)
    · exact .inl (List.mem_append_left _ h1)
    · exact .inr h1

/-- When nothing was leaving before an input, nothing is after it was carried through. -/
theorem leaving_settle {r : Rig lim} (h : r.session.leaving = []) (i : Input) :
    (settle (r.input i)).session.leaving = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k hk
  have h0 : ∀ k ∈ (r.input i).1.session.leaving, .closed k ∈ (r.input i).2 ∨ False := by
    intro k hk
    rcases leaving_input r i k hk with ⟨h1, _⟩ | h1
    · rw [h] at h1; cases h1
    · exact .inl h1
  have h1 := leaving_round _ _ _ (leaving_round _ _ _ h0) k hk
  rw [show ((((r.input i).1.round (r.input i).2).1.round
    ((r.input i).1.round (r.input i).2).2).2) = [] from round_round r i] at h1
  rcases h1 with h1 | h1
  · cases h1
  · exact h1

/-- In a rig that comes from a fresh one, no stream is ever left leaving. -/
theorem leaving_run (output : Option DeviceFormat) (limit : Option Nat) (ops : List Op) :
    ((start lim output limit).run ops).session.leaving = [] := by
  have h0 : (start lim output limit).session.leaving = [] := rfl
  unfold run
  generalize start lim output limit = r at h0
  induction ops generalizing r with
  | nil => exact h0
  | cons op ops ih =>
    refine ih _ ?_
    cases op with
    | request q => exact leaving_settle h0 (.request q)
    | event ev => exact leaving_settle h0 (.device ev)
    | advance d =>
      unfold step advance
      dsimp only
      generalize r.device.demands _ _ _ = evs
      replace h0 : ({ r with device := r.device.advance (runs r.session) d } :
        Rig lim).session.leaving = [] := h0
      generalize ({ r with device := _ } : Rig lim) = q at h0
      induction evs generalizing q with
      | nil => exact h0
      | cons ev evs ih2 => exact ih2 _ (leaving_settle h0 (.device ev))

/-! ### Rest (M-10) -/

/-- Time matters to a key exactly when an entry with its key does. -/
theorem runs_iff {s : Session lim} {k : StreamKey} :
    runs s k = true ↔ ∃ e ∈ s.entries, e.key = k ∧ e.stream.wantsTime = true := by
  unfold runs
  split
  · rename_i e he
    obtain ⟨h1, h2⟩ := findKey_some he
    constructor
    · intro h; exact ⟨e, h1, h2, h⟩
    · rintro ⟨x, hx, hk, h⟩
      rw [eq_of_key s.wf.keys h1 hx (h2.trans hk.symm)]; exact h
  · rename_i hn
    constructor
    · nofun
    · rintro ⟨x, hx, rfl, _⟩
      rw [findKey_of_mem hx] at hn; cases hn

/-- When the session needs no clock, time matters to no key. -/
theorem runs_of_not_needsClock {s : Session lim} (h : s.needsClock = false) (k : StreamKey) :
    runs s k = false := by
  cases hw : runs s k with
  | false => rfl
  | true =>
    obtain ⟨e, he, _, ht⟩ := runs_iff.mp hw
    exact absurd ht (by simpa using List.any_eq_false.mp h e he)

/-- A key wants a tick exactly when an entry with its key does. -/
theorem wants_iff {s : Session lim} {k : StreamKey} :
    wants s k = true ↔ ∃ e ∈ s.entries, e.key = k ∧ e.stream.wantsTick = true := by
  unfold wants
  split
  · rename_i e he
    obtain ⟨h1, h2⟩ := findKey_some he
    constructor
    · intro h; exact ⟨e, h1, h2, h⟩
    · rintro ⟨x, hx, hk, h⟩
      rw [eq_of_key s.wf.keys h1 hx (h2.trans hk.symm)]; exact h
  · rename_i hn
    constructor
    · nofun
    · rintro ⟨x, hx, rfl, _⟩
      rw [findKey_of_mem hx] at hn; cases hn

/-- When the session needs no tick, no key wants one. -/
theorem wants_of_not_needsTick {s : Session lim} (h : s.needsTick = false) (k : StreamKey) :
    wants s k = false := by
  cases hw : wants s k with
  | false => rfl
  | true =>
    obtain ⟨e, he, _, ht⟩ := wants_iff.mp hw
    exact absurd ht (by simpa using List.any_eq_false.mp h e he)

/-- When the session needs no clock, no key wants a tick. -/
theorem wants_of_not_needsClock {s : Session lim} (h : s.needsClock = false) (k : StreamKey) :
    wants s k = false := wants_of_not_needsTick (needsTick_of_not_needsClock h) k

/-- With nothing playing, time changes nothing at all. -/
theorem advance_of_not_needsClock {r : Rig lim} (h : r.session.needsClock = false) (d : Nat) :
    r.advance d = r := by
  have hw := runs_of_not_needsClock h
  have h1 : r.device.demands lim.audioQueue (runs r.session) d = [] := by
    unfold Device.demands
    rw [List.filterMap_eq_nil_iff]
    intro l _; simp [Device.demandOf, hw]
  have h2 : r.device.advance (runs r.session) d = r.device := by
    unfold Device.advance
    simp only [hw, Bool.false_eq_true, ↓reduceIte, List.map_id_fun', id]
  unfold advance
  rw [h1, h2]; rfl

/-- With no frame queued and no gap to be counted, no tick is asked for. -/
theorem nextTick_of_not_needsTick {r : Rig lim} (h : r.session.needsTick = false) :
    r.nextTick = none := by
  have hw := wants_of_not_needsTick h
  simp [nextTick, Device.nextTick, hw]

/-- A stream that wants time is open. -/
theorem _root_.LeanGtk.Audio.Stream.serving_of_wantsTime {st : Stream lim}
    (h : st.wantsTime = true) : st.serving = true := by
  unfold Stream.wantsTime Stream.hasFrames Stream.expecting at h
  cases hs : st.serving <;> simp_all

/-- A serving stream is not closed. -/
theorem _root_.LeanGtk.Audio.Stream.not_closed_of_serving {st : Stream lim}
    (h : st.serving = true) : st.isClosed = false := by
  unfold Stream.serving at h
  cases hc : st.isClosed <;> simp_all

/-- When a stream wants a tick, the tick asked for is the first moment at which some such stream
has the frames due that its line waits for, which is at least one. -/
theorem nextTick_of_needsTick {r : Rig lim} (hh : Holds r) (h : r.session.needsTick = true) :
    ∃ t, r.nextTick = some t ∧ 0 < t ∧
      (∃ l ∈ r.device.lines, wants r.session l.key = true ∧ 0 < l.period ∧ l.period ≤ l.due t) ∧
      ∀ d < t, ∀ l ∈ r.device.lines, wants r.session l.key = true → l.due d < l.period := by
  have hrate : ∀ l ∈ r.device.lines, 0 < l.rate := by
    intro l hl
    have h1 := hh l.key
    rw [Device.find_of_mem hl] at h1
    obtain ⟨e, _, _, _, h2⟩ := openRate_eq_some.mp h1.symm
    replace h2 : e.stream.spec.rate = l.rate := h2
    rw [← h2]
    exact Nat.lt_of_lt_of_le (by decide) e.stream.valid.1
  obtain ⟨e, he, hw⟩ := List.any_eq_true.mp h
  obtain ⟨l0, hl0, _⟩ := hh.line he
    (Stream.not_closed_of_serving (Stream.serving_of_wantsTime (Stream.wantsTime_of_wantsTick hw)))
  obtain ⟨hm0, hk0⟩ := Device.find_some hl0
  have hw0 : wants r.session l0.key = true := wants_iff.mpr ⟨e, he, hk0.symm, hw⟩
  unfold nextTick Device.nextTick
  cases hm : ((r.device.lines.filter fun l => wants r.session l.key).map Line.wait).min? with
  | none =>
    have := List.min?_eq_none_iff.mp hm
    have h2 : l0 ∈ r.device.lines.filter fun l => wants r.session l.key :=
      List.mem_filter.mpr ⟨hm0, hw0⟩
    rw [List.map_eq_nil_iff.mp this] at h2; cases h2
  | some t =>
    obtain ⟨h1, h2⟩ := List.min?_eq_some_iff.mp hm
    obtain ⟨l, hl, hlt⟩ := List.mem_map.mp h1
    obtain ⟨hl, hlw⟩ := List.mem_filter.mp hl
    have hdue : l.period ≤ l.due t := (le_framesDue_iff (hrate l hl) _ _ _).mpr
      (Nat.le_of_eq hlt)
    refine ⟨t, rfl, ?_, ⟨l, hl, hlw, l.period_pos, hdue⟩, ?_⟩
    · apply Nat.pos_of_ne_zero
      rintro rfl
      rw [l.due_zero] at hdue
      have := l.period_pos
      omega
    · intro d hd x hx hxw
      apply framesDue_lt_of_lt_durationUntil (hrate x hx)
      exact Nat.lt_of_lt_of_le hd
        (h2 _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, hxw⟩)))

/-! ### One stream among others -/

/-- An event for another stream, carried through, does not touch a stream or its line. -/
theorem find_event_of_ne (r : Rig lim) {ev : Event} {k' k : StreamKey}
    (hk : ev.key? = some k') (h : k' ≠ k) :
    (r.event ev).session.findKey k = r.session.findKey k ∧
      (r.event ev).device.find k = r.device.find k := by
  have one : ∀ (q : Rig lim) (e : Event), e.key? = some k' →
      ((q.input (.device e)).1.session.findKey k = q.session.findKey k ∧
        (q.input (.device e)).1.device.find k = q.device.find k) ∧
      ∀ x ∈ (q.input (.device e)).2, x.key? = some k' := by
    intro q e he
    have ha := key_actions_event q.session he
    refine ⟨⟨findKey_event_of_ne _ he h, ?_⟩, ?_⟩
    · exact Device.find_perform_of_ne _ fun a hm => by rw [ha a hm]; exact h
    · intro x hx
      obtain ⟨a, hm, hans⟩ := List.mem_filterMap.mp hx
      rw [(Device.key_answer hans).1, ha a hm]
  have many : ∀ (evs : List Event) (q : Rig lim), (∀ e ∈ evs, e.key? = some k') →
      ((q.round evs).1.session.findKey k = q.session.findKey k ∧
        (q.round evs).1.device.find k = q.device.find k) ∧
      ∀ x ∈ (q.round evs).2, x.key? = some k' := by
    intro evs
    induction evs with
    | nil => intro q _; exact ⟨⟨rfl, rfl⟩, nofun⟩
    | cons e evs ih =>
      intro q hq
      obtain ⟨⟨a1, a2⟩, a3⟩ := one q e (hq e List.mem_cons_self)
      obtain ⟨⟨b1, b2⟩, b3⟩ := ih (q.input (.device e)).1
        fun x hx => hq x (List.mem_cons_of_mem _ hx)
      rw [round_cons]
      refine ⟨⟨b1.trans a1, b2.trans a2⟩, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact a3 x hx
      · exact b3 x hx
  obtain ⟨⟨a1, a2⟩, a3⟩ := one r ev hk
  obtain ⟨⟨b1, b2⟩, b3⟩ := many _ (r.input (.device ev)).1 a3
  obtain ⟨⟨c1, c2⟩, _⟩ := many _ ((r.input (.device ev)).1.round (r.input (.device ev)).2).1 b3
  exact ⟨c1.trans (b1.trans a1), c2.trans (b2.trans a2)⟩

/-- A demand, carried through: the stream is fed, and when it ends its line is gone. -/
theorem find_demand (r : Rig lim) {k : StreamKey} {e : Entry lim}
    (he : r.session.findKey k = some e) (ho : e.stream.isClosed = false) {n : Nat}
    (hn : n ≤ lim.audioQueue) :
    (r.event (.demand k n)).session.findKey k =
        some { e with stream := (e.stream.feed n).2 } ∧
      (r.event (.demand k n)).device.find k =
        if (e.stream.feed n).2.isClosed then none else r.device.find k := by
  obtain ⟨hm, rfl⟩ := findKey_some he
  obtain ⟨he', hc, hev⟩ := event_of_mem hm (ev := .demand e.key n) rfl
  have hdev : e.device (.demand e.key n) =
      { stream := (e.stream.feed n).2, fault := e.fault, pcm := some (e.stream.feed n).1
        actions := drained e (e.stream.feed n).2 } := by
    simp only [Entry.device, Stream.demand, hn, ↓reduceIte]
  have hfind : (r.input (.device (.demand e.key n))).1.session.findKey e.key =
      some { e with stream := (e.stream.feed n).2 } := by
    show (r.session.event _).session.findKey _ = _
    rw [hev, findKey_apply_self, hdev]
  have hacts : (r.session.step (.device (.demand e.key n))).actions =
      drained e (e.stream.feed n).2 := by
    show (r.session.event _).actions = _
    rw [hev]
    show (e.device _).actions = _
    rw [hdev]
  have hans : (r.input (.device (.demand e.key n))).2 =
      (drained e (e.stream.feed n).2).filterMap Device.answer := by
    show (r.session.step _).actions.filterMap _ = _
    rw [hacts]
  have hline : (r.input (.device (.demand e.key n))).1.device =
      r.device.perform (drained e (e.stream.feed n).2) := by
    show r.device.perform (r.session.step _).actions = _
    rw [hacts]
  unfold event settle
  dsimp only
  cases hcl : (e.stream.feed n).2.isClosed with
  | false =>
    have hd : drained e (e.stream.feed n).2 = [] := by simp [drained, hcl]
    rw [hd] at hline
    rw [hans, hd]
    refine ⟨hfind, ?_⟩
    show (r.input (.device (.demand e.key n))).1.device.find e.key = r.device.find e.key
    rw [hline]; rfl
  | true =>
    have hd : drained e (e.stream.feed n).2 = [.drain e.key] := by simp [drained, hcl, ho]
    rw [hans, hd]
    rw [hd] at hline
    generalize (r.input (.device (.demand e.key n))).1 = q at hfind hline
    obtain ⟨hm2, hk2⟩ := findKey_some hfind
    obtain ⟨he2, hc2, hev2⟩ := event_of_mem hm2 (ev := .closed e.key) rfl
    have hfail : Entry.device { e with stream := (e.stream.feed n).2 } (.closed e.key) =
        { stream := (e.stream.feed n).2, fault := e.fault } := by
      simp [Entry.device, Entry.fail, hcl]
    have h1 : (q.session.event (.closed e.key)).session.findKey e.key =
        some { e with stream := (e.stream.feed n).2 } := by
      rw [hev2]
      refine (findKey_apply_self he2 _ hc2).trans ?_
      rw [hfail]
    have h2 : (q.session.event (.closed e.key)).actions = [] := by
      rw [hev2]
      show (Entry.device { e with stream := (e.stream.feed n).2 } _).actions = []
      rw [hfail]
    have h3 : q.input (.device (.closed e.key)) =
        ({ session := (q.session.event (.closed e.key)).session, device := q.device
           capture := q.record (.device (.closed e.key))
            (q.session.event (.closed e.key)).pcm }, []) := by
      unfold input after
      simp only [Session.step, h2]; rfl
    have h4 : List.filterMap Device.answer [Action.drain e.key] = [.closed e.key] := rfl
    rw [h4, round_cons, h3]
    refine ⟨h1, ?_⟩
    show q.device.find e.key = _
    rw [hline]
    show (r.device.drop e.key).find e.key = _
    rw [Device.find_drop]; simp

/-- Time that a stream does not want, or that has no line, leaves it alone; so does the time of
the others. -/
theorem find_foldl_of_ne (evs : List Event) (k : StreamKey) (r : Rig lim)
    (h : ∀ ev ∈ evs, ∃ k', ev.key? = some k' ∧ k' ≠ k) :
    (evs.foldl event r).session.findKey k = r.session.findKey k ∧
      (evs.foldl event r).device.find k = r.device.find k := by
  induction evs generalizing r with
  | nil => exact ⟨rfl, rfl⟩
  | cons ev evs ih =>
    obtain ⟨k', h1, h2⟩ := h ev List.mem_cons_self
    obtain ⟨a1, a2⟩ := find_event_of_ne r h1 h2
    obtain ⟨b1, b2⟩ := ih (r.event ev) fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b1.trans a1, b2.trans a2⟩

/-- What a line asks for is about its key. -/
theorem key_demandOf {most : Nat} {w : StreamKey → Bool} {d : Nat} {l : Line} {ev : Event}
    (h : Device.demandOf most w d l = some ev) :
    w l.key = true ∧ ev = .demand l.key (min (l.due d) most) := by
  unfold Device.demandOf at h
  split at h
  · rename_i h1; exact ⟨h1.1, (Option.some.inj h).symm⟩
  · cases h

/-- Time leaves a stream alone that does not want it. -/
theorem find_advance_idle (r : Rig lim) (d : Nat) {k : StreamKey}
    (hw : runs r.session k = false) :
    (r.advance d).session.findKey k = r.session.findKey k ∧
      (r.advance d).device.find k = r.device.find k := by
  unfold advance
  have h := find_foldl_of_ne (r.device.demands lim.audioQueue (runs r.session) d) k
    { r with device := r.device.advance (runs r.session) d } (by
      intro ev hev
      obtain ⟨l, _, hl⟩ := List.mem_filterMap.mp hev
      obtain ⟨h1, rfl⟩ := key_demandOf hl
      exact ⟨l.key, rfl, fun hk => by rw [hk, hw] at h1; cases h1⟩)
  refine ⟨h.1, h.2.trans ?_⟩
  show (r.device.advance _ d).find k = _
  rw [Device.find_advance, hw]
  simp

/-- Time feeds a stream that wants it exactly the frames due, at most `lim.audioQueue`; and
its line goes on, unless the stream has ended. -/
theorem find_advance_line (r : Rig lim) (d : Nat) {k : StreamKey} {e : Entry lim} {l : Line}
    (he : r.session.findKey k = some e) (hl : r.device.find k = some l)
    (hw : e.stream.wantsTime = true) :
    ∃ st u, Stream.Handed e.stream st (e.stream.moved (min (l.due d) lim.audioQueue)) u ∧
      (r.advance d).session.findKey k = some { e with stream := st } ∧
      (r.advance d).device.find k = if st.isClosed then none else some (l.advance d) := by
  have ho := Stream.not_closed_of_serving (Stream.serving_of_wantsTime hw)
  have hwk : runs r.session k = true := by unfold runs; rw [he]; exact hw
  obtain ⟨hml, hkl⟩ := Device.find_some hl
  obtain ⟨as, bs, hsplit⟩ := List.append_of_mem hml
  have hnd := r.device.nodup
  rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnd
  obtain ⟨_, hbs, has⟩ := hnd
  have hbs := (List.nodup_cons.mp hbs).1
  have hne1 : ∀ x ∈ as, x.key ≠ k := by
    intro x hx; rw [← hkl]; exact has _ (List.mem_map_of_mem hx) _ List.mem_cons_self
  have hne2 : ∀ x ∈ bs, x.key ≠ k := by
    intro x hx h; exact hbs (by rw [hkl, ← h]; exact List.mem_map_of_mem hx)
  have hoth : ∀ xs : List Line, (∀ x ∈ xs, x.key ≠ k) →
      ∀ ev ∈ xs.filterMap (Device.demandOf lim.audioQueue (runs r.session) d),
        ∃ k', ev.key? = some k' ∧ k' ≠ k := by
    intro xs hx ev hev
    obtain ⟨x, hm, h1⟩ := List.mem_filterMap.mp hev
    obtain ⟨_, rfl⟩ := key_demandOf h1
    exact ⟨x.key, rfl, hx x hm⟩
  have hline : (r.device.advance (runs r.session) d).find k = some (l.advance d) := by
    rw [Device.find_advance, hl, hwk]; rfl
  unfold advance Device.demands
  rw [hsplit, List.filterMap_append, List.filterMap_cons, List.foldl_append]
  obtain ⟨a1, a2⟩ := find_foldl_of_ne _ k
    { r with device := r.device.advance (runs r.session) d } (hoth as hne1)
  generalize (as.filterMap _).foldl event _ = q at a1 a2
  replace a1 : q.session.findKey k = some e := a1.trans he
  replace a2 : q.device.find k = some (l.advance d) := a2.trans hline
  by_cases h0 : min (l.due d) lim.audioQueue = 0
  · have hdem : Device.demandOf lim.audioQueue (runs r.session) d l = none := by
      simp [Device.demandOf, h0]
    rw [hdem, h0]
    dsimp only
    obtain ⟨b1, b2⟩ := find_foldl_of_ne _ k q (hoth bs hne2)
    refine ⟨e.stream, 0, ?_, b1.trans a1, ?_⟩
    · have : e.stream.moved 0 = [] := by unfold Stream.moved; split <;> simp
      rw [this]; exact .refl _
    · rw [ho]; exact b2.trans a2
  · have hdem : Device.demandOf lim.audioQueue (runs r.session) d l =
        some (.demand k (min (l.due d) lim.audioQueue)) := by
      unfold Device.demandOf
      rw [hkl, hwk]
      simp only [h0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    rw [hdem]
    dsimp only
    rw [List.foldl_cons]
    obtain ⟨c1, c2⟩ := find_demand q a1 ho (Nat.min_le_right (l.due d) lim.audioQueue)
    obtain ⟨b1, b2⟩ := find_foldl_of_ne _ k
      (q.event (.demand k (min (l.due d) lim.audioQueue))) (hoth bs hne2)
    exact ⟨_, _, e.stream.handed_feed _, b1.trans c1, by rw [b2, c2, a2]⟩

/-! ### No drift (M-1, M-5) -/

/-- What the passing of time does to a stream: the first `n` of its queued frames are played,
in order, and nothing is dropped. It ends, drained, exactly when it was draining and these
were all. -/
structure Plays (st st' : Stream lim) (n : Nat) : Prop where
  /-- The format stays. -/
  spec : st'.spec = st.spec
  /-- The first `n` frames are gone from the queue. -/
  contents : st'.contents = st.contents.drop n
  /-- They were delivered. -/
  delivered : st'.status.delivered = st.status.delivered + min n st.contents.length
  /-- Nothing was accepted. -/
  accepted : st'.status.accepted = st.status.accepted
  /-- Nothing was dropped. -/
  dropped : st'.status.dropped = st.status.dropped
  /-- The end of a drain. -/
  phase : st'.phase =
    if st.phase = .draining ∧ st.contents.length ≤ n then .closed true else st.phase

/-- No frames, no change. -/
theorem Plays.refl (st : Stream lim) : Plays st st 0 where
  spec := rfl
  contents := rfl
  delivered := by simp
  accepted := rfl
  dropped := rfl
  phase := by
    have := st.not_draining_empty
    simp only [Nat.le_zero_eq, List.length_eq_zero_iff, this, ↓reduceIte]

/-- Playing in two parts is playing at once. -/
theorem Plays.trans {a b c : Stream lim} {m n : Nat} (h1 : Plays a b m) (h2 : Plays b c n) :
    Plays a c (m + n) where
  spec := h2.spec.trans h1.spec
  contents := by rw [h2.contents, h1.contents, List.drop_drop]
  delivered := by
    rw [h2.delivered, h1.delivered, h1.contents, List.length_drop]; omega
  accepted := h2.accepted.trans h1.accepted
  dropped := h2.dropped.trans h1.dropped
  phase := by
    rw [h2.phase, h1.phase, h1.contents, List.length_drop]
    by_cases hd : a.phase = .draining
    · by_cases hm : a.contents.length ≤ m
      · have : a.contents.length ≤ m + n := by omega
        simp [hd, hm, this]
      · by_cases hn : a.contents.length ≤ m + n
        · have : a.contents.length - m ≤ n := by omega
          simp [hd, hm, hn, this]
        · have : ¬ a.contents.length - m ≤ n := by omega
          simp [hd, hm, hn, this]
    · simp [hd]

/-- After the last queued frame, more time plays nothing. -/
theorem Plays.more {a b : Stream lim} {m n : Nat} (h : Plays a b m) (hm : a.contents.length ≤ m)
    (hn : m ≤ n) : Plays a b n where
  spec := h.spec
  contents := by
    rw [h.contents, List.drop_of_length_le hm, List.drop_of_length_le (Nat.le_trans hm hn)]
  delivered := by rw [h.delivered]; omega
  accepted := h.accepted
  dropped := h.dropped
  phase := by
    rw [h.phase]
    simp only [hm, Nat.le_trans hm hn]

/-- A handover from a serving stream plays the frames asked for. -/
theorem Plays.of_handed {st st' : Stream lim} {n u : Nat}
    (h : Stream.Handed st st' (st.moved n) u)
    (hs : st.serving = true) : Plays st st' n := by
  have hm : st.moved n = st.contents.take n := by simp [Stream.moved, hs]
  rw [hm] at h
  have hc : st'.contents = st.contents.drop n := by
    have h1 := h.contents
    conv at h1 => rhs; rw [← List.take_append_drop n st.contents]
    exact List.append_cancel_left h1
  refine ⟨h.config.1, hc, ?_, h.accepted, h.dropped, ?_⟩
  · rw [h.delivered, List.length_take]
  · rw [h.phase, hc]
    simp only [List.drop_eq_nil_iff]

/-- A queue never holds more than one advance may ask for. -/
theorem length_contents_le (st : Stream lim) : st.contents.length ≤ lim.audioQueue := by
  have h1 := Queue.length_contents st.queue
  have h2 := st.queue.queued_le_cap
  have h3 := st.queue.cap_le
  unfold Stream.contents
  omega

/-- Time leaves a stream with an empty queue as it is, but for its underruns. -/
theorem plays_empty (ds : List Nat) (r : Rig lim) (hh : Holds r) {k : StreamKey}
    {e : Entry lim} (he : r.session.findKey k = some e) (h0 : e.stream.contents = []) :
    ∃ st, (ds.foldl advance r).session.findKey k = some { e with stream := st } ∧
      Plays e.stream st 0 := by
  induction ds generalizing r e with
  | nil => exact ⟨e.stream, he, .refl _⟩
  | cons d ds ih =>
    have hh' : Holds (r.advance d) :=
      step_keeps (P := Holds) (fun _ i h => h.input i) (fun _ w d h => h.advance w d) hh
        (.advance d)
    obtain ⟨st, h1, h2⟩ : ∃ st, (r.advance d).session.findKey k =
        some { e with stream := st } ∧ Plays e.stream st 0 := by
      cases hw : e.stream.wantsTime with
      | false =>
        have : runs r.session k = false := by unfold runs; rw [he]; exact hw
        exact ⟨e.stream, (find_advance_idle r d this).1.trans he, .refl _⟩
      | true =>
        have hs := Stream.serving_of_wantsTime hw
        obtain ⟨hm, hk⟩ := findKey_some he
        obtain ⟨l, hl, _⟩ := hh.line hm (Stream.not_closed_of_serving hs)
        rw [hk] at hl
        obtain ⟨st, u, h1, h2, _⟩ := find_advance_line r d he hl hw
        have hp : e.stream.moved (min (l.due d) lim.audioQueue) = e.stream.moved 0 := by
          simp [Stream.moved, h0]
        rw [hp] at h1
        exact ⟨st, h2, .of_handed h1 hs⟩
    have h3 : st.contents = [] := by rw [h2.contents, h0]; rfl
    obtain ⟨st', h4, h5⟩ := ih (r.advance d) hh' h1 h3
    exact ⟨st', h4, h2.trans h5⟩

/-- No drift through the session: however time is cut into advances, a stream that wants time
has played exactly the frames due for the whole of it. -/
theorem plays_run (ds : List Nat) (r : Rig lim) (hh : Holds r) {k : StreamKey} {e : Entry lim}
    {l : Line} (he : r.session.findKey k = some e) (hl : r.device.find k = some l)
    (hw : e.stream.wantsTime = true) :
    ∃ st, (ds.foldl advance r).session.findKey k = some { e with stream := st } ∧
      Plays e.stream st (l.due ds.sum) := by
  induction ds generalizing r e l with
  | nil => exact ⟨e.stream, he, by rw [List.sum_nil, l.due_zero]; exact .refl _⟩
  | cons d ds ih =>
    have hh' : Holds (r.advance d) :=
      step_keeps (P := Holds) (fun _ i h => h.input i) (fun _ w d h => h.advance w d) hh
        (.advance d)
    have hs := Stream.serving_of_wantsTime hw
    obtain ⟨st, u, h1, h2, h3⟩ := find_advance_line r d he hl hw
    have hp := Plays.of_handed h1 hs
    have hq := length_contents_le e.stream
    rw [List.sum_cons, l.due_add]
    by_cases h0 : e.stream.contents.length ≤ min (l.due d) lim.audioQueue
    · have h4 : st.contents = [] := by rw [hp.contents]; exact List.drop_of_length_le h0
      obtain ⟨st', h5, h6⟩ := plays_empty ds (r.advance d) hh' h2 h4
      refine ⟨st', h5, (hp.trans h6).more h0 ?_⟩
      have := Nat.min_le_left (l.due d) lim.audioQueue
      omega
    · have hmin : min (l.due d) lim.audioQueue = l.due d := by omega
      rw [hmin] at hp h0
      have h4 : st.phase = e.stream.phase := by rw [hp.phase]; simp [h0]
      have hcl : st.isClosed = false := by
        have := Stream.not_closed_of_serving hs
        unfold Stream.isClosed at this ⊢
        rw [h4]; exact this
      rw [hcl] at h3
      have hw' : st.wantsTime = true := by
        obtain ⟨_, _, _, _, c5, c6, _⟩ := h1.config
        have hf : st.hasFrames = true := by
          rw [Session.hasFrames_iff]
          have hs' := hs
          unfold Stream.serving at hs'
          refine ⟨?_, ?_, hcl, ?_⟩
          · rw [c6]; cases hx : e.stream.started <;> simp_all
          · rw [c5]; cases hx : e.stream.paused <;> simp_all
          · rw [hp.contents]; intro hn; exact h0 (List.drop_eq_nil_iff.mp hn)
        simp [Stream.wantsTime, hf]
      obtain ⟨st', h5, h6⟩ := ih (r.advance d) hh' h2 h3 hw'
      exact ⟨st', h5, hp.trans h6⟩

end Rig

/-! ## Laws of the recorder (M-8) -/

/-- Joining buffers joins their bytes. -/
theorem toList_foldl_append (bs : List ByteArray) (b : ByteArray) :
    (bs.foldl (· ++ ·) b).data.toList =
      b.data.toList ++ (bs.map (·.data.toList)).flatten := by
  induction bs generalizing b with
  | nil => simp
  | cons x bs ih =>
    rw [List.foldl_cons, ih, ByteArray.data_append, Array.toList_append]
    simp [List.append_assoc]

/-- A track with one more buffer has the bytes of that buffer after its own. -/
theorem Track.toList_bytes_cons (t : Track) (b : ByteArray) (n m : Nat) :
    ({ t with chunks := b :: t.chunks, size := n, missed := m } : Track).bytes.data.toList =
      t.bytes.data.toList ++ b.data.toList := by
  unfold Track.bytes
  rw [toList_foldl_append, toList_foldl_append]
  simp [ByteArray.emptyWithCapacity]

/-- Adding a buffer keeps the names of a track. -/
theorem Track.names_add (t : Track) (limit : Nat) (p : Pcm) :
    (t.add limit p).key = t.key ∧ (t.add limit p).id = t.id ∧
      (t.add limit p).spec = t.spec := by
  unfold Track.add
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-- What a track says of the bytes `sent` to its stream: it has them in order from the first
on, at most `limit`, and `missed` counts the rest. -/
structure Track.Keeps (t : Track) (limit : Nat) (sent : List UInt8) : Prop where
  /-- The bytes kept come first, and the others are counted. -/
  prefix_ : ∃ rest, sent = t.bytes.data.toList ++ rest ∧ rest.length = t.missed
  /-- The size is that of the bytes kept. -/
  size : t.bytes.data.toList.length = t.size
  /-- The limit holds. -/
  le : t.size ≤ limit

/-- One more buffer. -/
theorem Track.Keeps.add {t : Track} {limit : Nat} {sent : List UInt8} (h : t.Keeps limit sent)
    (p : Pcm) : (t.add limit p).Keeps limit (sent ++ p.bytes.data.toList) := by
  obtain ⟨⟨rest, h1, h2⟩, h3, h4⟩ := h
  unfold Track.add
  by_cases hm : t.missed = 0
  · have hr : rest = [] := List.eq_nil_of_length_eq_zero (h2.trans hm)
    subst hr
    rw [List.append_nil] at h1
    by_cases hf : t.size + p.bytes.size ≤ limit
    · simp only [hm, hf, and_self, ↓reduceIte]
      refine ⟨⟨[], ?_, ?_⟩, ?_, hf⟩
      · rw [Track.toList_bytes_cons t p.bytes _ 0, h1, List.append_nil]
      · rfl
      · rw [Track.toList_bytes_cons t p.bytes _ 0, List.length_append, h3, length_data_toList]
    · simp only [hm, hf, and_false, ↓reduceIte]
      have hq : (p.take (p.spec.framesOfBytes (limit - t.size))).bytes.data.toList =
          p.bytes.data.toList.take
            (p.spec.bytesOfFrames (p.spec.framesOfBytes (limit - t.size))) := by
        show (p.bytes.extract (0 * _) _).data.toList = _
        rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
        simp [Spec.bytesOfFrames]
      have hle := p.spec.bytesOfFrames_framesOfBytes_le (limit - t.size)
      generalize p.spec.bytesOfFrames (p.spec.framesOfBytes (limit - t.size)) = m at hq hle
      generalize (p.take (p.spec.framesOfBytes (limit - t.size))).bytes = q at hq
      have hql : q.size = min m p.bytes.size := by
        rw [← length_data_toList, hq, List.length_take, length_data_toList]
      refine ⟨⟨p.bytes.data.toList.drop m, ?_, ?_⟩, ?_, ?_⟩
      · rw [Track.toList_bytes_cons, hq, h1, List.append_assoc, List.take_append_drop]
      · rw [List.length_drop, length_data_toList]
        show p.bytes.size - m = p.bytes.size - q.size
        omega
      · rw [Track.toList_bytes_cons, List.length_append, h3, length_data_toList]
      · show t.size + q.size ≤ limit
        omega
  · simp only [hm, false_and, ↓reduceIte]
    refine ⟨⟨rest ++ p.bytes.data.toList, ?_, ?_⟩, h3, h4⟩
    · rw [h1, List.append_assoc]; rfl
    · rw [List.length_append, h2, length_data_toList]

/-- The recorder after a buffer, seen from one key. -/
theorem Capture.find_record (c : Capture) (k' : StreamKey) (id : StreamId) (p : Pcm)
    (k : StreamKey) :
    (c.record k' id p).find k =
      if k' = k then
        some (((c.find k).getD { key := k, id, spec := p.spec }).add c.limit p)
      else c.find k := by
  have hmap : ∀ ts : List Track,
      (ts.map fun t => if t.key == k' then t.add c.limit p else t).find? (·.key == k) =
        (ts.find? (·.key == k)).map fun t => if k' = k then t.add c.limit p else t := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have hk : (if t.key == k' then t.add c.limit p else t).key = t.key := by
        split
        · exact (t.names_add _ _).1
        · rfl
      rw [List.map_cons, List.find?_cons, List.find?_cons, hk]
      by_cases h : t.key = k
      · subst h
        simp only [beq_self_eq_true, Option.map_some]
        by_cases h2 : k' = t.key
        · subst h2; simp only [beq_self_eq_true, ↓reduceIte]
        · simp only [h2, beq_eq_false_iff_ne.mpr (Ne.symm h2), Bool.false_eq_true, ↓reduceIte]
      · simp only [beq_eq_false_iff_ne.mpr h, ih]
  unfold Capture.record
  split
  · rename_i hs
    unfold Capture.find at hs ⊢
    dsimp only
    rw [hmap]
    split
    · rename_i h; subst h
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
      simp [ht]
    · simp
  · rename_i hs
    have hs : c.find k' = none := by simpa using hs
    have hk := (Track.names_add { key := k', id, spec := p.spec } c.limit p).1
    unfold Capture.find at hs ⊢
    dsimp only
    rw [List.find?_append, List.find?_cons, hk]
    by_cases h : k' = k
    · subst h; simp [hs]
    · simp [h, beq_eq_false_iff_ne.mpr h]

namespace Rig

open Session

variable {lim : Limits}

/-- What a step hands over has the device's format of the stream. -/
theorem spec_of_pcm {s : Session lim} {ev : Event} {k : StreamKey} {e : Entry lim} {p : Pcm}
    (hk : ev.key? = some k) (he : s.findKey k = some e) (hp : (s.event ev).pcm = some p) :
    p.spec = e.stream.deviceSpec := by
  obtain ⟨hm, rfl⟩ := findKey_some he
  obtain ⟨_, _, h3⟩ := event_of_mem hm hk
  rw [h3] at hp
  replace hp : (e.device ev).pcm = some p := hp
  have hf : ∀ r, (e.fail r).pcm = none := by intro r; unfold Entry.fail; split <;> rfl
  cases ev with
  | take _ c => rw [← Option.some.inj hp]; exact e.stream.spec_take c
  | demand _ n =>
    simp only [Entry.device, Stream.demand] at hp
    split at hp
    · rename_i q st h
      split at h
      · rw [← Option.some.inj hp, ← (Prod.mk.inj (Except.ok.inj h)).1]
        exact e.stream.spec_feed n
      · cases h
    · cases hp
  | failed _ r => exact absurd ((hf r).symm.trans hp) nofun
  | lost r => exact absurd ((hf r).symm.trans hp) nofun
  | closed _ => exact absurd ((hf _).symm.trans hp) nofun
  | _ => cases hp

/-- A key that was given out keeps the id and the format of its stream. -/
theorem names_step {s : Session lim} (i : Input) {k : StreamKey} (hk : k < s.nextKey)
    {x : Entry lim} (hx : (s.step i).session.findKey k = some x) :
    ∃ e, s.findKey k = some e ∧ e.id = x.id ∧ e.stream.deviceSpec = x.stream.deviceSpec := by
  obtain ⟨hm, rfl⟩ := findKey_some hx
  rcases s.step_entry i x hm with ⟨e, he, h1, h2, h3⟩ | ⟨_, _, _, _, h2, _⟩
  · refine ⟨e, h2 ▸ findKey_of_mem he, h1, ?_⟩
    have h4 := (h3 { stream := e.stream } rfl).1
    obtain ⟨h5, h6, _⟩ := Stream.History.run_config { stream := e.stream } (opsFor e i)
    unfold Stream.deviceSpec
    rw [← h4, h5, h6]
  · rw [h2] at hk; exact absurd hk (Nat.lt_irrefl _)

/-- The recorder has, for each stream, what the record `h` of the session says was handed
over, under the stream's own names. -/
structure Traced (h : History lim) (limit : Option Nat) (r : Rig lim) : Prop where
  /-- The record is of this session. -/
  session : h.session = r.session
  /-- The limit stays. -/
  limit : r.capture.map (·.limit) = limit
  /-- A track has the bytes of its key; without a track there were none. -/
  sent : ∀ c, r.capture = some c → ∀ k, match c.find k with
    | some t => t.Keeps c.limit (h.sent k)
    | none => h.sent k = []
  /-- A track has the names and the format of its stream. -/
  names : ∀ c, r.capture = some c → ∀ k t, c.find k = some t → k < r.session.nextKey ∧
    ∀ e, r.session.findKey k = some e → t.id = e.id ∧ t.spec = e.stream.deviceSpec

/-- Every input keeps the trace. -/
theorem Traced.input {h : History lim} {limit : Option Nat} {r : Rig lim}
    (t : Traced h limit r) (i : Input) : Traced (h.step i) limit (r.input i).1 := by
  obtain ⟨hs, hl, h1, h2⟩ := t
  have hsess : (h.step i).session = (r.input i).1.session := by
    show (h.session.step i).session = _; rw [hs]; rfl
  have hsent : ∀ k, (h.step i).sent k =
      h.sent k ++ if i.key? = some k then bytesOf (r.session.step i).pcm else [] := by
    intro k; show h.sent k ++ _ = _; rw [hs]
  have hnext := r.session.step_nextKey i
  -- Nothing recorded.
  have same : r.record i (r.session.step i).pcm = r.capture →
      (∀ k, i.key? = some k → bytesOf (r.session.step i).pcm = []) →
      Traced (h.step i) limit (r.input i).1 := by
    intro hr hb
    have hcap : (r.input i).1.capture = r.capture := hr
    refine ⟨hsess, by rw [hcap]; exact hl, ?_, ?_⟩
    · intro c hc k
      have : (h.step i).sent k = h.sent k := by
        rw [hsent]
        split
        · rename_i hk; rw [hb k hk, List.append_nil]
        · rw [List.append_nil]
      rw [this]
      exact h1 c (hcap ▸ hc) k
    · intro c hc k t ht
      obtain ⟨a1, a2⟩ := h2 c (hcap ▸ hc) k t ht
      refine ⟨Nat.lt_of_lt_of_le a1 hnext, ?_⟩
      intro x hx
      obtain ⟨e, he, b1, b2⟩ := names_step i a1 hx
      obtain ⟨c1, c2⟩ := a2 e he
      exact ⟨c1.trans b1, c2.trans b2⟩
  cases hc : r.capture with
  | none =>
    refine ⟨hsess, ?_, ?_, ?_⟩
    · have : (r.input i).1.capture = none := by
        show r.record i _ = none; unfold record; rw [hc]
      rw [this, ← hl, hc]
    all_goals
      intro c hc'
      have : (r.input i).1.capture = none := by
        show r.record i _ = none; unfold record; rw [hc]
      rw [this] at hc'; cases hc'
  | some c =>
    cases hk : i.key? with
    | none => exact same (by unfold record; rw [hc, hk]) (by rw [hk]; nofun)
    | some k0 =>
      cases hp : (r.session.step i).pcm with
      | none => exact same (by unfold record; rw [hc, hk, hp]) (fun _ _ => by rw [hp]; rfl)
      | some p =>
        obtain ⟨e0, he0⟩ : ∃ e, r.session.findKey k0 = some e := by
          cases hf : r.session.findKey k0 with
          | some e => exact ⟨e, rfl⟩
          | none =>
            rw [r.session.pcm_of_findKey_none i hk hf] at hp; cases hp
        have hspec : p.spec = e0.stream.deviceSpec := by
          cases i with
          | request _ => cases hk
          | device ev => exact spec_of_pcm hk he0 hp
        have hcap : (r.input i).1.capture = some (c.record k0 e0.id p) := by
          show r.record i (r.session.step i).pcm = _
          unfold record; rw [hc, hk, hp]
          dsimp only
          rw [he0]; rfl
        have hlim : (c.record k0 e0.id p).limit = c.limit := by
          unfold Capture.record; split <;> rfl
        have hk0 : k0 < r.session.nextKey := by
          obtain ⟨a1, a2⟩ := findKey_some he0
          exact Nat.lt_of_le_of_lt (Nat.le_of_eq a2.symm) (r.session.wf.keys_lt e0 a1)
        refine ⟨hsess, ?_, ?_, ?_⟩
        · rw [hcap, ← hl, hc]; exact congrArg some hlim
        · intro c' hc' k
          rw [hcap] at hc'
          have hc' := Option.some.inj hc'
          subst hc'
          rw [hlim, c.find_record, hsent, hk, hp]
          have hold := h1 c hc k
          by_cases hkk : k0 = k
          · subst hkk
            simp only [↓reduceIte, bytesOf]
            cases hf : c.find k0 with
            | some t => rw [hf] at hold; exact hold.add p
            | none =>
              rw [hf] at hold
              replace hold : h.sent k0 = [] := hold
              rw [hold]
              exact Track.Keeps.add ⟨⟨[], rfl, rfl⟩, rfl, Nat.zero_le _⟩ p
          · have : ¬ some k0 = some k := fun h => hkk (Option.some.inj h)
            simp only [hkk, this, ↓reduceIte, List.append_nil]
            exact hold
        · intro c' hc' k t ht
          rw [hcap] at hc'
          have hc' := Option.some.inj hc'
          subst hc'
          rw [c.find_record] at ht
          have old : ∀ u, c.find k = some u → u.id = t.id → u.spec = t.spec →
              k < (r.input i).1.session.nextKey ∧
                ∀ e, (r.input i).1.session.findKey k = some e →
                  t.id = e.id ∧ t.spec = e.stream.deviceSpec := by
            intro u hu g1 g2
            obtain ⟨a1, a2⟩ := h2 c hc k u hu
            refine ⟨Nat.lt_of_lt_of_le a1 hnext, ?_⟩
            intro x hx
            obtain ⟨e, he, b1, b2⟩ := names_step i a1 hx
            obtain ⟨c1, c2⟩ := a2 e he
            exact ⟨g1.symm.trans (c1.trans b1), g2.symm.trans (c2.trans b2)⟩
          by_cases hkk : k0 = k
          · subst hkk
            simp only [↓reduceIte] at ht
            have ht := Option.some.inj ht
            obtain ⟨_, n1, n2⟩ :=
              ((c.find k0).getD { key := k0, id := e0.id, spec := p.spec }).names_add c.limit p
            rw [ht] at n1 n2
            cases hf : c.find k0 with
            | some u => rw [hf] at n1 n2; exact old u hf n1.symm n2.symm
            | none =>
              rw [hf] at n1 n2
              refine ⟨Nat.lt_of_lt_of_le hk0 hnext, ?_⟩
              intro x hx
              obtain ⟨e, he, b1, b2⟩ := names_step i hk0 hx
              rw [he0] at he
              have he := Option.some.inj he
              subst he
              exact ⟨n1.trans b1, n2.trans (hspec.trans b2)⟩
          · simp only [hkk, ↓reduceIte] at ht
            exact old t ht rfl rfl

/-- The request of an input. -/
def _root_.LeanGtk.Audio.Input.request? : Input → Option Request
  | .request q => some q
  | .device _ => none

/-- The request of an operation. -/
def Op.request? : Op → Option Request
  | .request q => some q
  | .event _ | .advance _ => none

/-- The rig is what some inputs of a session lead to, whose requests are `qs`, and its recorder
agrees with the record of that session. -/
def Reached (output : Option DeviceFormat) (limit : Option Nat) (qs : List Request)
    (r : Rig lim) : Prop :=
  ∃ is : List Input, is.filterMap Input.request? = qs ∧
    Traced (History.run { session := Session.empty lim output } is) limit r

/-- One more input. -/
theorem Reached.input {output : Option DeviceFormat} {limit : Option Nat} {qs : List Request}
    {r : Rig lim} (h : Reached output limit qs r) (i : Input) :
    Reached output limit (qs ++ i.request?.toList) (r.input i).1 := by
  obtain ⟨is, h1, h2⟩ := h
  refine ⟨is ++ [i], ?_, ?_⟩
  · rw [List.filterMap_append, h1]
    cases i <;> rfl
  · have : History.run { session := Session.empty lim output } (is ++ [i]) =
        (History.run { session := Session.empty lim output } is).step i := by
      simp [History.run, List.foldl_append]
    rw [this]
    exact h2.input i

/-- M-8 for the whole rig: whatever happens to a fresh rig, its session is what the requests,
in order, and some events of the device lead to, and its recorder has the bytes of that. -/
theorem reached_run (output : Option DeviceFormat) (limit : Option Nat) (ops : List Op) :
    Reached output limit (ops.filterMap Op.request?) ((start lim output limit).run ops) := by
  have hE : ∀ qs (r : Rig lim) ev, Reached output limit qs r →
      Reached output limit qs (r.input (.device ev)).1 := by
    intro qs r ev h
    have := h.input (.device ev)
    rwa [show (Input.device ev).request?.toList = [] from rfl, List.append_nil] at this
  have h0 : Reached output limit [] (start lim output limit) := by
    refine ⟨[], rfl, rfl, ?_, ?_, ?_⟩
    · cases limit <;> rfl
    · intro c hc
      cases limit with
      | none => cases hc
      | some n => rw [← Option.some.inj hc]; intro _; rfl
    · intro c hc
      cases limit with
      | none => cases hc
      | some n => rw [← Option.some.inj hc]; intro _ _ ht; cases ht
  have key : ∀ (ops : List Op) (qs : List Request) (r : Rig lim), Reached output limit qs r →
      Reached output limit (qs ++ ops.filterMap Op.request?) (r.run ops) := by
    intro ops
    induction ops with
    | nil => intro qs r h; simpa [run] using h
    | cons op ops ih =>
      intro qs r h
      have hop : Reached output limit (qs ++ op.request?.toList) (r.step op) := by
        cases op with
        | request q => exact settle_keeps (hE _) (h.input (.request q))
        | event ev =>
          rw [show (Op.event ev).request?.toList = [] from rfl, List.append_nil]
          exact settle_keeps (hE _) (hE _ _ ev h)
        | advance d =>
          rw [show (Op.advance d).request?.toList = [] from rfl, List.append_nil]
          unfold step advance
          dsimp only
          generalize r.device.demands _ _ _ = evs
          replace h : Reached output limit qs
              { r with device := r.device.advance (runs r.session) d } := by
            obtain ⟨is, a, b1, b2, b3, b4⟩ := h
            exact ⟨is, a, b1, b2, b3, b4⟩
          generalize ({ r with device := _ } : Rig lim) = q at h
          induction evs generalizing q with
          | nil => exact h
          | cons ev evs ih2 => exact ih2 _ (settle_keeps (hE _) (hE _ _ ev h))
      have := ih _ _ hop
      rw [List.append_assoc] at this
      have e : (op :: ops).filterMap Op.request? =
          op.request?.toList ++ ops.filterMap Op.request? := by
        rw [List.filterMap_cons]; cases op.request? <;> rfl
      rw [e]; exact this
  simpa using key ops [] _ h0

end Rig

end LeanGtk.Audio.Null
