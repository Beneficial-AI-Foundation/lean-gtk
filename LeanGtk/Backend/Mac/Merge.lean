import LeanGtk.Backend.Mac.Event
import LeanGtk.Backend.Mac.Magnify

/-! # Merging the input that waits on macOS (Plan.md §4.1 S-7, §4.6 H-3, H-9; docs/macos-frames-plan.md §5.3)

While a frame is built, records of the shim wait. This module says which two neighbours one record can stand
for, and what a list of records becomes. It is pure and knows nothing of the loop.

| Two neighbours | One record if | It is |
|---|---|---|
| pointer moves | the modifiers are equal | the second one, byte for byte |
| scrolls | both are precise, at one place with equal modifiers, not in opposite directions, and nothing passes `lim.side * 64` | the second one with the sum of the distances |
| pinches that only change | they are at one place, not one larger and one smaller, and no change passes the limits of `MagnifyEvent.bounded` | the second one with the change of the product |

Everything else stays where it is, and nothing is merged across it: buttons, keys, the clicks of a wheel, the
begin and the end of a pinch, and a record that cannot be read.

`Held` is a record that is not handed on yet, with the number of records it stands for. `Held.add?` takes one
more, `Held.run` is the rest of a list after it, and `run` is a whole list. So a loop that reads one record at a
time does the steps of `run`: `Held.run_some`, `Held.run_none`, `Held.run_nil`, or all at once `Held.run_take`.
-/

namespace LeanGtk.Mac.Merge
open Bytes

/-- What a record is for merging. Everything that is not named here is `other`. -/
inductive Kind where
  /-- The pointer moved, also with a button held. -/
  | move (e : PointerEvent)
  /-- A scroll, precise or not, as the runtime gets it: within the limits. -/
  | scroll (e : ScrollEvent)
  /-- A pinch that neither begins nor ends. -/
  | pinch (r : Magnify.Report)
  /-- Anything else, and every record that cannot be read. -/
  | other
  deriving DecidableEq, Repr, Inhabited

/-- What a record is, by the decoders of the backend. The one for a pinch comes first: it looks at the tag and
gives up at once for everything else. -/
def kind (lim : Limits) (record : ByteArray) : Kind :=
  match Magnify.decode lim record with
  | .ok r => if Magnify.phases r.phase = [.changed] then .pinch r else .other
  | .error _ => match Event.decode lim record with
    | .ok e => match e.raw with
      | .pointer p => if p.action = .move then .move p else .other
      | .scroll s => .scroll s
      | _ => .other
    | .error _ => .other

/-- The two distances of a scroll as they stand in the record, before any limit. -/
private def distances (b : ByteArray) : Option (Int × Int) :=
  match (Reader.ofBytesAt b 24 "AppKit").i32le with
  | .error _ => none
  | .ok (dx, r) => match r.i32le with
    | .error _ => none
    | .ok (dy, _) => some (dx.toInt, dy.toInt)

/-- The record says these distances itself: no limit has cut them. AppKit counts the other way. -/
private def whole (b : ByteArray) (delta : Point) : Bool :=
  distances b = some (-delta.x.units, -delta.y.units)

/-- The record with other distances. All other bytes stay. -/
private def rewrite (b : ByteArray) (delta : Point) : ByteArray :=
  b.extract 0 24 ++
    (((Writer.empty 8).i32le (Int32.ofInt (-delta.x.units))).i32le (Int32.ofInt (-delta.y.units))).bytes ++
    b.extract 32 b.size

/-- Not one positive and one negative. Zero goes with either. -/
private def agree (x y : Int) : Bool := 0 ≤ x && 0 ≤ y || x ≤ 0 && y ≤ 0

/-- Two distances along one axis can be added: they are not opposite, and the sum is within the limit. Then
each of them is too. -/
private def adds (lim : Limits) (x y : Int) : Bool :=
  agree x y && (x + y).natAbs ≤ lim.side * 64

/-- Two scrolls one after the other, as one: the second one with both distances. -/
def scrolls (e f : ScrollEvent) : ScrollEvent :=
  {f with delta := ⟨⟨e.delta.x.units + f.delta.x.units⟩, ⟨e.delta.y.units + f.delta.y.units⟩⟩}

/-- This record is read as exactly this scroll, and not as a pinch. -/
private def reads (lim : Limits) (c : ByteArray) (e : ScrollEvent) : Bool :=
  match Magnify.decode lim c, Event.decode lim c with
  | .error _, .ok v => v.raw = .scroll e && v.scale.isNone && v.label = "" && v.editor = 0
  | _, _ => false

/-- The change of the product of two pinches, in 1/65536: `(1 + a/65536) * (1 + b/65536)` is
`1 + (a + b + a*b/65536) / 65536`. The last term is rounded to the nearest whole number, halves up. -/
def product (a b : Int) : Int := a + b + (a * b + 32768) / 65536

/-- The change of a pinch reaches a program as it is. -/
private def allowed (change : Int) : Bool := MagnifyEvent.least ≤ change && change ≤ MagnifyEvent.most

/-- The record that stands for `a` followed by `b`, if there is one. A sum of scrolls is read back before it is
used, so a record that would say anything else (a number that does not fit, for example) is never made. -/
def join? (lim : Limits) (a b : ByteArray) : Option ByteArray :=
  match kind lim a, kind lim b with
  | .move e, .move f => if e.modifiers = f.modifiers then some b else none
  | .scroll e, .scroll f =>
    if e.precise && f.precise && e.position = f.position && e.modifiers = f.modifiers &&
        adds lim e.delta.x.units f.delta.x.units && adds lim e.delta.y.units f.delta.y.units &&
        whole a e.delta && whole b f.delta then
      let c := rewrite b (scrolls e f).delta
      if reads lim c (scrolls e f) then some c else none
    else none
  | .pinch r, .pinch s =>
    let change := product r.change.toInt s.change.toInt
    if r.x = s.x && r.y = s.y && agree r.change.toInt s.change.toInt && allowed r.change.toInt && allowed s.change.toInt && allowed change then
      some {s with change := Int32.ofInt change}.record
    else none
  | _, _ => none

/-! ## A list of records -/

/-- A record that is not handed on yet. -/
structure Held where
  /-- What would be handed on now. -/
  record : ByteArray
  /-- How many records it stands for. -/
  count : Nat

/-- A record that has just been read. -/
def Held.start (record : ByteArray) : Held := ⟨record, 1⟩

/-- Take one more record into the held one, if they merge and it stands for fewer than `lim.eventQueue`. -/
def Held.add? (lim : Limits) (h : Held) (b : ByteArray) : Option Held :=
  if h.count < lim.eventQueue then (join? lim h.record b).map (⟨·, h.count + 1⟩) else none

/-- What is handed on for a held record and those that follow it. The simple definition; compiled code runs
`Held.runFast`. -/
def Held.run (lim : Limits) (h : Held) : List ByteArray → List ByteArray
  | [] => [h.record]
  | b :: bs => match h.add? lim b with
    | some g => Held.run lim g bs
    | none => h.record :: Held.run lim (.start b) bs

private def Held.runLoop (lim : Limits) (h : Held) (rev : List ByteArray) : List ByteArray → List ByteArray
  | [] => (h.record :: rev).reverse
  | b :: bs => match h.add? lim b with
    | some g => Held.runLoop lim g rev bs
    | none => Held.runLoop lim (.start b) (h.record :: rev) bs

/-- `Held.run` with tail calls only. -/
def Held.runFast (lim : Limits) (h : Held) (bs : List ByteArray) : List ByteArray := Held.runLoop lim h [] bs

private theorem Held.runLoop_eq (lim : Limits) (bs : List ByteArray) : ∀ (h : Held) (rev : List ByteArray),
    Held.runLoop lim h rev bs = rev.reverse ++ h.run lim bs := by
  induction bs with
  | nil => simp [runLoop, run]
  | cons b bs ih =>
    intro h rev
    rw [runLoop, run]
    split <;> simp [ih]

/-- The fast loop is the simple definition. -/
@[csimp] theorem Held.run_eq_fast : @Held.run = @Held.runFast := by
  funext lim h bs
  simp [runFast, runLoop_eq]

/-- The reference for a list of records: each one is taken into the one before it as long as they merge, at most
`lim.eventQueue` records into one. -/
def run (lim : Limits) : List ByteArray → List ByteArray
  | [] => []
  | a :: rest => (Held.start a).run lim rest

/-- Read on until a record does not merge. The result is what to hand on first, and what is left with the
record that did not merge at its head. -/
def Held.take (lim : Limits) (h : Held) : List ByteArray → Held × List ByteArray
  | [] => (h, [])
  | b :: bs => match h.add? lim b with
    | some g => Held.take lim g bs
    | none => (h, b :: bs)

/-! ## Properties of the steps -/

/-- Nothing waits any more: the held record is handed on. -/
theorem Held.run_nil (lim : Limits) (h : Held) : h.run lim [] = [h.record] := rfl

/-- The next record merges. -/
theorem Held.run_some {lim : Limits} {h g : Held} {b : ByteArray} (ok : h.add? lim b = some g)
    (bs : List ByteArray) : h.run lim (b :: bs) = g.run lim bs := by rw [run, ok]

/-- The next record does not merge: the held one is handed on, and the next one starts anew. -/
theorem Held.run_none {lim : Limits} {h : Held} {b : ByteArray} (no : h.add? lim b = none)
    (bs : List ByteArray) : h.run lim (b :: bs) = h.record :: Merge.run lim (b :: bs) := by
  rw [run, no]; rfl

/-- The first record of the result and the rest of it, read by `Held.take`. -/
theorem Held.run_take (lim : Limits) (h : Held) (bs : List ByteArray) :
    h.run lim bs = (h.take lim bs).1.record :: Merge.run lim (h.take lim bs).2 := by
  induction bs generalizing h with
  | nil => rfl
  | cons b bs ih =>
    cases e : h.add? lim b with
    | none => rw [run_none e, take, e]
    | some g => rw [run_some e, take, e, ih]

/-- What `Held.take` has taken: the records in front of the rest, one by one. The rest is empty or begins with a
record that does not merge. -/
theorem Held.take_spec (lim : Limits) (h : Held) (bs : List ByteArray) :
    ∃ front, bs = front ++ (h.take lim bs).2 ∧ front.foldlM (Held.add? lim) h = some (h.take lim bs).1 ∧
      ∀ b rest, (h.take lim bs).2 = b :: rest → (h.take lim bs).1.add? lim b = none := by
  induction bs generalizing h with
  | nil => exact ⟨[], rfl, rfl, nofun⟩
  | cons b bs ih =>
    cases e : h.add? lim b with
    | none =>
      simp only [take, e]
      exact ⟨[], rfl, rfl, fun _ _ eq => by cases eq; exact e⟩
    | some g =>
      obtain ⟨front, split, all, stop⟩ := ih g
      simp only [take, e]
      exact ⟨b :: front, by rw [List.cons_append, ← split], by simp [List.foldlM_cons, e, all], stop⟩

/-- Records that all merge leave one held record, and the rest of the list goes on from there. -/
theorem Held.run_append {lim : Limits} {h g : Held} {front : List ByteArray}
    (all : front.foldlM (Held.add? lim) h = some g) (rest : List ByteArray) :
    h.run lim (front ++ rest) = g.run lim rest := by
  induction front generalizing h with
  | nil => cases all; rfl
  | cons b bs ih =>
    cases e : h.add? lim b with
    | none => simp [List.foldlM_cons, e] at all
    | some k =>
      rw [List.cons_append, run_some e]
      exact ih (by simpa [List.foldlM_cons, e] using all)

/-- What taking one more record means. -/
theorem Held.add?_eq {lim : Limits} {h g : Held} {b : ByteArray} :
    h.add? lim b = some g ↔
      h.count < lim.eventQueue ∧ join? lim h.record b = some g.record ∧ g.count = h.count + 1 := by
  unfold add?
  split
  · next few =>
    cases join? lim h.record b with
    | none => simp
    | some c =>
      obtain ⟨r, n⟩ := g
      simp [few, eq_comm]
  · next full => simp [full]

/-! ## Properties of one merge -/

/-- A move is a pointer event of the backend. -/
theorem kind_move {lim : Limits} {b : ByteArray} {e : PointerEvent} (h : kind lim b = .move e) :
    e.action = .move ∧ ∃ v, Event.decode lim b = .ok v ∧ v.raw = .pointer e := by
  unfold kind at h
  repeat' split at h
  all_goals cases h
  exact ⟨by assumption, _, by assumption, by assumption⟩

/-- A scroll is a scroll event of the backend. -/
theorem kind_scroll {lim : Limits} {b : ByteArray} {e : ScrollEvent} (h : kind lim b = .scroll e) :
    ∃ v, Event.decode lim b = .ok v ∧ v.raw = .scroll e := by
  unfold kind at h
  repeat' split at h
  all_goals cases h
  exact ⟨_, by assumption, by assumption⟩

/-- A pinch is exactly the record of its report, with a phase that only changes. -/
theorem kind_pinch {lim : Limits} {b : ByteArray} {r : Magnify.Report} :
    kind lim b = .pinch r ↔ Magnify.decode lim b = .ok r ∧ Magnify.phases r.phase = [.changed] := by
  constructor
  · intro h
    unfold kind at h
    repeat' split at h
    all_goals cases h
    exact ⟨by assumption, by assumption⟩
  · rintro ⟨ok, phase⟩
    simp [kind, ok, phase]

/-- Two moves become the second one. -/
theorem join?_move {lim : Limits} {a b c : ByteArray} {e : PointerEvent} (k : kind lim a = .move e)
    (h : join? lim a b = some c) : c = b ∧ ∃ f, kind lim b = .move f ∧ e.modifiers = f.modifiers := by
  unfold join? at h
  rw [k] at h
  split at h
  · next eq same =>
    cases eq
    split at h
    · next mods => cases h; exact ⟨rfl, _, same, mods⟩
    · cases h
  all_goals simp at *

private theorem adds_ok {lim : Limits} {x y : Int} (h : adds lim x y = true) :
    (0 ≤ x ∧ 0 ≤ y ∨ x ≤ 0 ∧ y ≤ 0) ∧ (x + y).natAbs ≤ lim.side * 64 := by
  simpa [adds, agree] using h

private theorem reads_ok {lim : Limits} {c : ByteArray} {e : ScrollEvent} (h : reads lim c e = true) :
    Event.decode lim c = .ok {raw := .scroll e} ∧ kind lim c = .scroll e := by
  unfold reads at h
  split at h
  · next v no ok =>
    obtain ⟨raw, scale, label, editor⟩ := v
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    exact ⟨ok, by simp [kind, no, ok]⟩
  · cases h

/-- The bytes that hold no distance stay. -/
private theorem rewrite_rest (b : ByteArray) (delta : Point) (size : b.size = 128) (i : Nat)
    (out : i < 24 ∨ 32 ≤ i) : (rewrite b delta)[i]? = b[i]? := by
  have eight : (((Writer.empty 8).i32le (Int32.ofInt (-delta.x.units))).i32le
      (Int32.ofInt (-delta.y.units))).bytes.size = 8 := by
    have empty : (Writer.empty 8).size = 0 := rfl
    change Writer.size _ = 8
    simp [Writer.size_i32le, empty]
  unfold rewrite
  generalize (((Writer.empty 8).i32le _).i32le _).bytes = mid at eight
  have total : (b.extract 0 24 ++ mid ++ b.extract 32 b.size).size = 128 := by
    simp [ByteArray.size_append, ByteArray.size_extract, eight, size]
  by_cases inside : i < 128
  · rw [getElem?_pos _ i (by omega), getElem?_pos b i (by omega)]
    congr 1
    rcases out with low | high
    · rw [ByteArray.getElem_append_left (by simp [ByteArray.size_append, ByteArray.size_extract, size]; omega),
        ByteArray.getElem_append_left (by simp [ByteArray.size_extract, size]; omega), ByteArray.getElem_extract]
      simp
    · rw [ByteArray.getElem_append_right (by simp [ByteArray.size_append, ByteArray.size_extract, size, eight]; omega),
        ByteArray.getElem_extract]
      congr 1
      simp [ByteArray.size_append, ByteArray.size_extract, size, eight]
      omega
  · rw [getElem?_neg _ i (by omega), getElem?_neg b i (by omega)]

/-- Two scrolls become the second one with both distances. The first part is what allowed it. -/
theorem join?_scroll {lim : Limits} {a b c : ByteArray} {e : ScrollEvent} (k : kind lim a = .scroll e)
    (h : join? lim a b = some c) : ∃ f, kind lim b = .scroll f ∧
      (e.precise = true ∧ f.precise = true ∧ e.position = f.position ∧ e.modifiers = f.modifiers ∧
        (0 ≤ e.delta.x.units ∧ 0 ≤ f.delta.x.units ∨ e.delta.x.units ≤ 0 ∧ f.delta.x.units ≤ 0) ∧
        (0 ≤ e.delta.y.units ∧ 0 ≤ f.delta.y.units ∨ e.delta.y.units ≤ 0 ∧ f.delta.y.units ≤ 0) ∧
        (e.delta.x.units + f.delta.x.units).natAbs ≤ lim.side * 64 ∧
        (e.delta.y.units + f.delta.y.units).natAbs ≤ lim.side * 64) ∧
      Event.decode lim c = .ok {raw := .scroll (scrolls e f)} ∧ kind lim c = .scroll (scrolls e f) ∧
      ∀ i, i < 24 ∨ 32 ≤ i → c[i]? = b[i]? := by
  unfold join? at h
  rw [k] at h
  split at h
  · simp at *
  · next eq same =>
    cases eq
    split at h
    · next ok =>
      dsimp only at h
      split at h
      · next back =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨⟨⟨⟨⟨⟨p, q⟩, place⟩, mods⟩, x⟩, y⟩, _⟩, _⟩ := ok
        have x := adds_ok x
        have y := adds_ok y
        have back := reads_ok back
        obtain ⟨v, ok, _⟩ := kind_scroll same
        exact ⟨_, same, ⟨p, q, place, mods, x.1, y.1, x.2, y.2⟩, back.1, back.2,
          rewrite_rest _ _ (Event.decode_ok ok).1⟩
      · cases h
    · cases h
  · simp at *
  · cases h

/-- Two pinches become the second one with the change of the product. The first part is what allowed it. -/
theorem join?_pinch {lim : Limits} {a b c : ByteArray} {r : Magnify.Report} (k : kind lim a = .pinch r)
    (h : join? lim a b = some c) : ∃ s, kind lim b = .pinch s ∧
      (r.place = s.place ∧ (0 ≤ r.change.toInt ∧ 0 ≤ s.change.toInt ∨ r.change.toInt ≤ 0 ∧ s.change.toInt ≤ 0) ∧
        MagnifyEvent.least ≤ r.change.toInt ∧ r.change.toInt ≤ MagnifyEvent.most ∧
        MagnifyEvent.least ≤ s.change.toInt ∧ s.change.toInt ≤ MagnifyEvent.most ∧
        MagnifyEvent.least ≤ product r.change.toInt s.change.toInt ∧
        product r.change.toInt s.change.toInt ≤ MagnifyEvent.most) ∧
      ∃ t : Magnify.Report, c = t.record ∧ kind lim c = .pinch t ∧ t.phase = s.phase ∧ t.place = s.place ∧
        t.change.toInt = product r.change.toInt s.change.toInt := by
  unfold join? at h
  rw [k] at h
  split at h
  · simp at *
  · simp at *
  · next s eq same =>
    cases eq
    dsimp only at h
    split at h
    · next ok =>
      cases h
      simp only [allowed, agree, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨x, y⟩, way⟩, ra⟩, sa⟩, lo, hi⟩ := ok
      obtain ⟨read, phase⟩ := kind_pinch.1 same
      have room := ((Magnify.decode_iff ..).1 read).2
      have fits : (Int32.ofInt (product r.change.toInt s.change.toInt)).toInt =
          product r.change.toInt s.change.toInt := by
        simp only [MagnifyEvent.least, MagnifyEvent.most] at lo hi
        exact Int32.toInt_ofInt_of_le (by omega) (by omega)
      exact ⟨s, same, ⟨by simp [Magnify.Report.place, x, y], way, ra.1, ra.2, sa.1, sa.2, lo, hi⟩, _, rfl,
        kind_pinch.2 ⟨(Magnify.decode_iff ..).2 ⟨rfl, room⟩, phase⟩, rfl, rfl, fits⟩
    · cases h
  · cases h

/-- Nothing merges with a record that is neither a move nor a scroll nor a pinch, before it. -/
theorem join?_other {lim : Limits} {a b : ByteArray} (k : kind lim a = .other) : join? lim a b = none := by
  unfold join?
  rw [k]

end LeanGtk.Mac.Merge
