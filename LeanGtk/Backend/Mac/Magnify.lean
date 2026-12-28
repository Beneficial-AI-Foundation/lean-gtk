import LeanGtk.Core.Bytes.Lemmas
import LeanGtk.Core.Bytes.Writer
import LeanGtk.Event.Input

/-! # The pinch gesture on macOS (Plan.md §3.4, §4.6 H-3, §4.10 B-1, B-6; docs/requests-plan.md §5.5)

The shim sends one record for each `magnifyWithEvent:` of AppKit. This module is pure: it reads the record
and says which events of a pinch it stands for. It does not know whether a gesture is open. The validator
(`Event/Validate.lean`) repairs the stream, as it does for every host.

**The record.** 128 bytes, little endian, in the layout of `Mac.Event`. Every other byte is zero.

| Offset | Field | Meaning |
|---|---|---|
| 0 | `tag` | 22 |
| 4 | `code` | the low 32 bits of `NSEvent.phase`, as AppKit gives them |
| 16, 20 | `x`, `y` | the place, in 1/64 point from the top left of the content, as for pointer events |
| 24 | `dx` | `NSEvent.magnification` times 65536, rounded, signed |

The shim puts a number that does not fit at the end of the range, and sends 0 for one that is no number. So
no value of AppKit costs an event, and in particular not the end of a gesture.

**The phase.** `NSEventPhase` is a set of bits.

| Bits | Events |
|---|---|
| 1 began | `began` |
| 2 stationary, 4 changed | `changed` |
| 8 ended | `ended` |
| 16 cancelled | `cancelled` |
| 32 may begin, alone | none: the fingers rest and nothing has begun |
| 0, or only unknown bits | `changed`, which the validator drops if no gesture is open |

Of several bits, began comes first, then the end, where cancelled is stronger than ended. The other bits do
not count beside these. So 1 with 8 is a whole gesture: `began` with the change, then `ended` with none.

**The change.** AppKit's `magnification` is what to add to a scale of 1: an item shown at scale `s` is
afterwards shown at `s * (1 + magnification)`. This is the change of `MagnifyEvent`, whose `factor` is
`1 + change / 65536`, so the number is handed on as it is. Each event speaks of the scale after the event
before, so the factors of a gesture multiply and the numbers are never added up. The limits of
`MagnifyEvent.bounded` hold for each event.

**The end of a gesture.** The queue of the shim merges and drops nothing, and the loop, which may merge changes
that waited (`Mac.Merge`), never merges a begin or an end. If the queue is full, the shim reports a
fault, as for any other record, and the window ends, so no gesture outlives a lost end. The loss of the
keyboard, minimizing and closing come as records of their own, at which the validator cancels an open
gesture. When a change of full screen begins, the shim repeats its last record with the phase 16. Without an
open gesture the validator drops that.
-/

namespace LeanGtk.Mac.Magnify
open Bytes

/-- The content of a record with tag 22. Every value of the fields is possible. -/
structure Report where
  /-- The bits of `NSEventPhase`. -/
  phase : UInt32
  /-- The place, in 1/64 point from the left of the content. -/
  x : Int32
  /-- The place, in 1/64 point from the top of the content. -/
  y : Int32
  /-- The change of the magnification, in 1/65536. -/
  change : Int32
  deriving DecidableEq, Repr, Inhabited

private def fields (r : Report) : Writer :=
  ((((((Writer.empty 128).u32le 22).u32le r.phase).u32le 0).u32le 0).i32le r.x).i32le r.y |>.i32le r.change

/-- The bytes of a record, as the shim writes them. The specification of `decode`. -/
def Report.record (r : Report) : ByteArray := ((fields r).zeros 100).bytes

private def bad (pos : Nat) (what : String) : Error := .malformed "AppKit pinch" pos what

/-- Read one record. It must be exactly the one of the report it is read as, so every unused field and byte
is zero. -/
def decode (lim : Limits) (b : ByteArray) : Result Report := do
  if b.size ≠ 128 then throw (bad 0 "expected one event")
  lim.check .displayReply b.size
  let (tag, r) ← (Reader.ofBytes b "AppKit pinch").u32le
  if tag ≠ 22 then throw (bad 0 "not a pinch")
  let (phase, r) ← r.u32le
  let (_, r) ← r.u32le
  let (_, r) ← r.u32le
  let (x, r) ← r.i32le
  let (y, r) ← r.i32le
  let (change, _) ← r.i32le
  let out : Report := { phase, x, y, change }
  if out.record ≠ b then throw (bad 8 "a field that must be zero")
  return out

/-- The phase bits say that the gesture starts. -/
def begins (phase : UInt32) : Bool := phase &&& 1 != 0

/-- How the gesture ends with these phase bits, if it does. -/
def last? (phase : UInt32) : Option MagnifyPhase :=
  if phase &&& 16 != 0 then some .cancelled else if phase &&& 8 != 0 then some .ended else none

/-- The phases that a program sees for these bits, at most two. The change belongs to the first one. -/
def phases (phase : UInt32) : List MagnifyPhase :=
  if begins phase then .began :: (last? phase).toList
  else match last? phase with
    | some p => [p]
    | none => if phase = 32 then [] else [.changed]

/-- The place in the content of the window. -/
def Report.place (r : Report) : Point := ⟨⟨r.x.toInt⟩, ⟨r.y.toInt⟩⟩

private def spread (place : Point) (change : Int) : List MagnifyPhase → List MagnifyEvent
  | [] => []
  | p :: rest => ⟨p, place, change⟩ :: rest.map fun q => ⟨q, place, 0⟩

/-- The events of a pinch that a report stands for, before any limit. -/
def Report.samples (r : Report) : List MagnifyEvent := spread r.place r.change.toInt (phases r.phase)

/-- The same as input of the runtime, within the limits. -/
def Report.events (lim : Limits) (r : Report) : List RawEvent :=
  r.samples.map fun e => (RawEvent.magnify e).clamp lim

/-! ## Properties -/

private theorem fields_size (r : Report) : ((fields r).zeros 100).size = 128 := by
  rw [(Writer.zeros_spec _ _).1]
  have empty : (Writer.empty 128).size = 0 := rfl
  simp [fields, Writer.size_u32le, Writer.size_i32le, empty]

/-- Every record has 128 bytes. -/
theorem Report.record_size (r : Report) : r.record.size = 128 := fields_size r

/-- The reader is where the writer was after these bytes. -/
private structure At (b : ByteArray) (w : Writer) (r : Reader) : Prop where
  bytes : r.bytes = b
  pos : r.pos = w.size
  stop : r.stop = 128

private theorem At.word {b : ByteArray} {w : Writer} {r : Reader} (h : At b w r) (x : UInt32)
    (more : (w.u32le x).Extends b) (room : w.size + 4 ≤ 128) :
    ∃ r', r.u32le = .ok (x, r') ∧ At b (w.u32le x) r' := by
  obtain ⟨rfl, pos, stop⟩ := h
  exact ⟨_, Reader.u32le_write pos (by omega) more, rfl, by simp [Reader.advance, pos, Writer.size_u32le], stop⟩

private theorem At.int {b : ByteArray} {w : Writer} {r : Reader} (h : At b w r) (x : Int32)
    (more : (w.i32le x).Extends b) (room : w.size + 4 ≤ 128) :
    ∃ r', r.i32le = .ok (x, r') ∧ At b (w.i32le x) r' := by
  obtain ⟨rfl, pos, stop⟩ := h
  exact ⟨_, Reader.i32le_write pos (by omega) more, rfl, by simp [Reader.advance, pos, Writer.size_i32le], stop⟩

private theorem decode_record (lim : Limits) (r : Report) (room : 128 ≤ lim.displayReply) :
    decode lim r.record = .ok r := by
  have same : r.record = ((fields r).zeros 100).bytes := rfl
  have size := r.record_size
  have e7 := (Writer.zeros_spec (fields r) 100).2
  rw [← same] at e7
  generalize hb : r.record = b at size e7
  unfold fields at e7
  have e6 := (Writer.extends_i32le _ r.change).trans e7
  have e5 := (Writer.extends_i32le _ r.y).trans e6
  have e4 := (Writer.extends_i32le _ r.x).trans e5
  have e3 := (Writer.extends_u32le _ 0).trans e4
  have e2 := (Writer.extends_u32le _ 0).trans e3
  have e1 := (Writer.extends_u32le _ r.phase).trans e2
  have empty : (Writer.empty 128).size = 0 := rfl
  have fits : lim.check .displayReply 128 = .ok () := (Limits.check_eq_ok_iff ..).2 room
  have a0 : At b (Writer.empty 128) (Reader.ofBytes b "AppKit pinch") := ⟨rfl, rfl, size⟩
  obtain ⟨r1, t1, a1⟩ := a0.word _ e1 (by simp [empty])
  obtain ⟨r2, t2, a2⟩ := a1.word _ e2 (by simp [Writer.size_u32le, empty])
  obtain ⟨r3, t3, a3⟩ := a2.word _ e3 (by simp [Writer.size_u32le, empty])
  obtain ⟨r4, t4, a4⟩ := a3.word _ e4 (by simp [Writer.size_u32le, empty])
  obtain ⟨r5, t5, a5⟩ := a4.int _ e5 (by simp [Writer.size_u32le, empty])
  obtain ⟨r6, t6, a6⟩ := a5.int _ e6 (by simp [Writer.size_u32le, Writer.size_i32le, empty])
  obtain ⟨r7, t7, _⟩ := a6.int _ e7 (by simp [Writer.size_u32le, Writer.size_i32le, empty])
  simp only [decode, size, fits, t1, t2, t3, t4, t5, t6, t7, hb, ne_eq, not_true_eq_false, ↓reduceIte, bind,
    Except.bind, pure, Except.pure]

private theorem record_front (r : Report) : ((Writer.empty 128).u32le 22).Extends r.record := by
  have e := (Writer.zeros_spec (fields r) 100).2
  unfold fields at e
  exact (Writer.extends_u32le _ r.phase).trans <| (Writer.extends_u32le _ 0).trans <|
    (Writer.extends_u32le _ 0).trans <| (Writer.extends_i32le _ r.x).trans <|
    (Writer.extends_i32le _ r.y).trans <| (Writer.extends_i32le _ r.change).trans e

/-- A record begins with its tag, in a whole word. -/
theorem Report.record_tag (r : Report) (source : String) :
    ∃ rest, (Reader.ofBytes r.record source).u32le = .ok (22, rest) := by
  have empty : (Writer.empty 128).size = 0 := rfl
  have stop : (Reader.ofBytes r.record source).stop = 128 := r.record_size
  exact ⟨_, Reader.u32le_write (w := Writer.empty 128) rfl (by rw [stop, empty]; omega) (record_front r)⟩

/-- The first four bytes of a record. -/
theorem Report.record_start (r : Report) : r.record.extract 0 4 = ⟨#[22, 0, 0, 0]⟩ := by
  have size := r.record_size
  have front := (record_front r).2
  generalize r.record = b at size front
  have four : ((Writer.empty 128).u32le 22).size = 4 := by
    have empty : (Writer.empty 128).size = 0 := rfl
    simp [Writer.size_u32le, empty]
  have at_ (i : Nat) (h : i < 4) : b[i]? = (⟨#[22, 0, 0, 0]⟩ : ByteArray)[i]? := by
    rw [front i (by omega)]
    match i, h with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  apply ByteArray.ext_getElem
  · rw [ByteArray.size_extract, size]; rfl
  · intro i h _
    have h : i < 4 := by simp [ByteArray.size_extract] at h; omega
    have e := at_ i h
    rw [getElem?_pos b i (by omega), getElem?_pos _ i (by simpa [ByteArray.size] using h)] at e
    simpa [ByteArray.getElem_extract] using Option.some.inj e

/-- The accepted records are exactly those of the reports, if the limits allow a record at all. -/
theorem decode_iff (lim : Limits) (b : ByteArray) (r : Report) :
    decode lim b = .ok r ↔ b = r.record ∧ 128 ≤ lim.displayReply := by
  constructor
  · intro h
    simp only [decode, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals try contradiction
    all_goals cases h
    rename_i same
    refine ⟨(Decidable.not_not.mp same).symm, ?_⟩
    have k : lim.check .displayReply b.size = .ok () := by assumption
    have k := (Limits.check_eq_ok_iff ..).1 k
    simp only [Limits.get] at k
    omega
  · rintro ⟨rfl, room⟩
    exact decode_record lim r room

/-- The change belongs to the first event, and an event beside it has none. -/
theorem Report.samples_eq (r : Report) : r.samples = match phases r.phase with
    | [] => []
    | p :: rest => ⟨p, r.place, r.change.toInt⟩ :: rest.map fun q => ⟨q, r.place, 0⟩ := by
  unfold samples
  cases phases r.phase <;> rfl

/-- The phases of the events are those of the bits. -/
theorem Report.samples_phases (r : Report) : r.samples.map (·.phase) = phases r.phase := by
  unfold samples
  cases phases r.phase <;> simp [spread, Function.comp_def]

/-- All events have the place of the report. -/
theorem Report.samples_place (r : Report) : ∀ e ∈ r.samples, e.position = r.place := by
  unfold samples
  cases phases r.phase with
  | nil => exact nofun
  | cons => simp +contextual [spread]

/-- A gesture begins at most once in a record, first, and it ends at most once, last. -/
theorem phases_cases (n : UInt32) :
    phases n = (if begins n then [.began] else
        if last? n = none ∧ n ≠ 32 then [.changed] else []) ++ (last? n).toList := by
  unfold phases
  cases begins n <;> cases last? n <;> simp

/-- Every event is within the limits. -/
theorem Report.events_ok (lim : Limits) (r : Report) : ∀ e ∈ r.events lim, e.InRange lim := by
  intro e mem
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 mem
  exact RawEvent.clamp_ok ..

end LeanGtk.Mac.Magnify
