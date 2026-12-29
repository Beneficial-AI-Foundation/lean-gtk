import LeanGtk.Backend.Win.Keymap
import LeanGtk.Core.Bytes.Reader
import LeanGtk.Core.Scale

/-! # Win32 event records v2 (Plan.md §3.4, §4.10 B-1/B-6; docs/windows.md)

A record is 136 bytes, little endian. The shim sends device pixels, wheel units and UTF-16 as
Windows gives them, and this module turns them into logical events. `parse` reads the fields,
`check` refuses what the shim never sends, `step` is total. The host samples the time and runs
the stream repair.

A record of the pointer can say when its message was made. `stamp?` reads that for the monitor of protected
actions (`Event/Arrival.lean`). The events that go to the program do not have it, so it changes no tap, drag
or gesture.
-/

namespace LeanGtk.Win
open Bytes

/-- What the meaning of a record depends on besides its bytes. -/
structure State where
  /-- The scale of the last geometry record. -/
  scale : Scale := .one
  /-- The size of the last geometry record. One notch may scroll a page. -/
  size : Size := ⟨⟨0⟩, ⟨0⟩⟩
  /-- The first half of a character, when the last press with text ended in one. -/
  high : Option UInt16 := none
  deriving DecidableEq, Inhabited

/-- What one record means. -/
structure Step where
  /-- The events in order: one, and after a key perhaps its text. -/
  events : List RawEvent
  /-- For the next record. -/
  state : State
  /-- Halves of characters that this record left without a partner. -/
  dropped : Nat := 0
  deriving DecidableEq, Inhabited

namespace Event

/-- The fields of a record. -/
structure Record where
  /-- Which event. -/
  tag : UInt32
  /-- A button or a scan code. -/
  code : UInt32 := 0
  /-- The modifier bits. -/
  flags : UInt32 := 0
  /-- 1 for a press that repeats. -/
  again : UInt32 := 0
  /-- Device pixels from the left, or the width. -/
  x : Int := 0
  /-- Device pixels from the top, or the height. -/
  y : Int := 0
  /-- Wheel units to the right. -/
  dx : Int := 0
  /-- Wheel units away from the user. -/
  dy : Int := 0
  /-- Dots per inch. -/
  dpi : UInt32 := 0
  /-- Lines per notch. -/
  lines : UInt32 := 0
  /-- The virtual-key code. -/
  virtual : UInt32 := 0
  /-- The text of a key. -/
  units : List UInt16 := []
  /-- When the message was made, in ms of a clock of Windows that wraps. -/
  stamp : Option UInt32 := none
  deriving DecidableEq, Repr, Inhabited

private def malformed (pos : Nat) (msg : String) : Error := .malformed "Win32" pos msg

/-- Read the fields of the layout and check the text field, which is the only one with a length, and that a
time that is not there is 0. -/
def parse (b : ByteArray) : Result (Record × Reader) := do
  let r := Reader.ofBytes b "Win32"
  let (tag,r) ← r.u32le
  let (code,r) ← r.u32le
  let (flags,r) ← r.u32le
  let (again,r) ← r.u32le
  let (x,r) ← r.i32le
  let (y,r) ← r.i32le
  let (dx,r) ← r.i32le
  let (dy,r) ← r.i32le
  let (dpi,r) ← r.u32le
  let (lines,r) ← r.u32le
  let (virtual,r) ← r.u32le
  let (size,r) ← r.u32le
  if size > 80 || size % 2 != 0 then throw (malformed 44 "text size")
  let (text,r) ← r.bytesN size.toNat
  let (padding,r) ← r.bytesN (80 - size.toNat)
  if padding.data.any (· != 0) then throw (malformed (48 + size.toNat) "text padding")
  let (stamp,r) ← r.u32le
  let (stamped,r) ← r.u32le
  if stamped > 1 || (stamped == 0 && stamp != 0) then throw (malformed 128 "time")
  return ({ tag, code, flags, again, x := x.toInt, y := y.toInt, dx := dx.toInt, dy := dy.toInt,
            dpi, lines, virtual, units := Utf16.unitsLE text,
            stamp := if stamped == 1 then some stamp else none }, r)

/-- Device pixels as a logical length. -/
def length (s : Scale) (px : Int) : Len := .ofRat ((px : Rat) / s.factor)

/-- The scale of a geometry record. 96 dots per inch are scale 1. -/
def scaleOf (dpi : UInt32) : Option Scale := Scale.ofRat? ((dpi.toNat : Rat) / 96)

/-- Refuse fields that do not belong to the event, and sizes beyond the limits. -/
def check (lim : Limits) (r : Record) : Result Unit := do
  let t := r.tag
  let key := t == 14 || t == 15
  let button := t == 11 || t == 12
  if t == 0 || t > 15 then throw (malformed 0 "event tag")
  if r.code != 0 && !(button && r.code < 5) && !(key && r.code < 512) then
    throw (malformed 4 "code")
  if r.flags ≥ 1024 || (t < 8 && r.flags != 0) then throw (malformed 8 "modifiers")
  if r.again > 1 || (t != 14 && r.again != 0) then throw (malformed 12 "repeat")
  if t != 1 && (t < 8 || t > 13) && (r.x != 0 || r.y != 0) then throw (malformed 16 "position")
  if t != 13 && (r.dx != 0 || r.dy != 0) then throw (malformed 24 "wheel")
  if t != 1 && r.dpi != 0 then throw (malformed 32 "dots per inch")
  if t != 13 && r.lines != 0 then throw (malformed 36 "lines")
  if r.virtual > 255 || (!key && r.virtual != 0) then throw (malformed 40 "virtual key")
  if t != 14 && !r.units.isEmpty then throw (malformed 44 "text")
  if (t < 8 || t > 13) && r.stamp.isSome then throw (malformed 128 "unexpected time")
  if t == 1 then
    if r.x < 0 || r.y < 0 then throw (malformed 16 "negative size")
    let some s := scaleOf r.dpi | throw (malformed 32 "dots per inch")
    let side := max r.x r.y
    lim.check .side side.toNat
    lim.check .side (((length s side).units.toNat + 63) / 64)

/-- The number of the toolkit for a button: 1 is the left one, 2 the middle and 3 the right. -/
def button (code : UInt32) : UInt8 :=
  match code with
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | n => n.toUInt8 + 1

/-- The distance for wheel units. A line has 16 logical pixels, so the usual three lines are the
48 of the other backends. `page` is the distance when the user has chosen pages. -/
def distance (lines : UInt32) (page : Len) (units : Int) : Len :=
  let notch : Rat := if lines == 0xffffffff then page.toRat else (lines.toNat * 16 : Nat)
  .ofRat (notch * units / 120)

/-- The meaning of a checked record. -/
def step (s : State) (r : Record) : Step :=
  let p : Point := ⟨length s.scale r.x, length s.scale r.y⟩
  let pointer := fun a : PointerAction =>
    Step.mk [.pointer ⟨a, p, Keymap.modifiers r.flags, none⟩] s 0
  let window := fun e : WindowEvent => Step.mk [.window e] s 0
  match r.tag.toNat with
  | 1 =>
    let scale := (scaleOf r.dpi).getD s.scale
    let size : Size := ⟨length scale r.x, length scale r.y⟩
    ⟨[.window (.resized size)], {s with scale, size}, 0⟩
  | 2 => window (.focus true)
  -- The next press belongs to another moment, so the half has lost its partner.
  | 3 => ⟨[.window (.focus false)], {s with high := none}, if s.high.isSome then 1 else 0⟩
  | 4 => window .closeRequested
  | 5 => window .mapped
  | 6 => window .unmapped
  | 7 => window .expose
  | 8 => pointer .enter
  | 9 => pointer .leave
  | 10 => pointer .move
  | 11 => pointer (.down (button r.code))
  | 12 => pointer (.up (button r.code))
  | 13 =>
    let delta : Point := ⟨distance r.lines s.size.w r.dx, distance r.lines s.size.h (-r.dy)⟩
    ⟨[.scroll ⟨p, delta, Keymap.modifiers r.flags, r.dx % 120 != 0 || r.dy % 120 != 0⟩], s, 0⟩
  | _ =>
    let (events, high, dropped) := Keymap.events s.high
      ⟨r.code, r.virtual, r.flags, r.tag == 14, r.again == 1, r.units⟩
    ⟨events, {s with high}, dropped⟩

/-- Whether a text event is within the limit for one paragraph. -/
def textFits (lim : Limits) : RawEvent → Bool
  | .text (.commit t) => t.utf8ByteSize ≤ lim.paragraphBytes
  | _ => true

/-- Decode exactly one record. The frame and the budget come before the fields. -/
def decode (lim : Limits) (s : State) (b : ByteArray) : Result Step :=
  if b.size ≠ 136 then .error (malformed 0 "expected one 136-byte event")
  else if b.size > lim.displayReply then
    .error (.limitExceeded .displayReply b.size lim.displayReply)
  else match parse b with
    | .error e => .error e
    | .ok (r, rest) =>
      if rest.pos = b.size ∧ r.units.length ≤ 40 then
        match check lim r with
        | .error e => .error e
        | .ok () =>
          let out := step s r
          if out.events.all (textFits lim) then
            .ok {out with events := out.events.map (·.clamp lim)}
          else .error (.limitExceeded .paragraphBytes (Keymap.read s.high
            ⟨r.code, r.virtual, r.flags, true, false, r.units⟩).text.utf8ByteSize lim.paragraphBytes)
      else .error (malformed rest.pos "inconsistent event size")

/-- The stamp of a record that `decode` accepts, if it has one. For any other bytes it says nothing useful. -/
def stamp? (b : ByteArray) : Option UInt32 :=
  match parse b with
  | .ok (r, _) => r.stamp
  | .error _ => none

/-- The field reader reached the end of this exact input. -/
def Consumed (b : ByteArray) : Prop := ∃ r rest, parse b = .ok (r, rest) ∧ rest.pos = b.size

private theorem step_length (s : State) (r : Record) :
    1 ≤ (step s r).events.length ∧ (step s r).events.length ≤ 2 := by
  unfold step
  dsimp only
  split <;> try exact ⟨Nat.le_refl 1, Nat.le_succ 1⟩
  obtain ⟨e, h | ⟨⟨t, h⟩, _⟩⟩ := Keymap.events_shape s.high
    ⟨r.code, r.virtual, r.flags, r.tag == 14, r.again == 1, r.units⟩
  · rw [h.1]; exact ⟨Nat.le_refl 1, Nat.le_succ 1⟩
  · rw [h]; exact ⟨Nat.le_succ 1, Nat.le_refl 2⟩

private theorem step_text (s : State) (r : Record) (t : String) (n : r.units.length ≤ 40)
    (h : RawEvent.text (.commit t) ∈ (step s r).events) : t.utf8ByteSize ≤ 123 := by
  unfold step at h
  dsimp only at h
  split at h <;> try (simp at h; done)
  have e := Keymap.events_text _ _ _ h
  have z := Keymap.read_size s.high
    ⟨r.code, r.virtual, r.flags, r.tag == 14, r.again == 1, r.units⟩
  rw [← e] at z
  dsimp only at z
  omega

private theorem clamp_text (lim : Limits) (e : RawEvent) (t : String)
    (h : e.clamp lim = .text (.commit t)) : e = .text (.commit t) := by
  unfold RawEvent.clamp at h
  split at h <;> simp_all

/-- What a success says about the input and the events. -/
theorem decode_ok {lim : Limits} {s : State} {b : ByteArray} {out : Step}
    (h : decode lim s b = .ok out) :
    b.size = 136 ∧ b.size ≤ lim.displayReply ∧ Consumed b ∧
    1 ≤ out.events.length ∧ out.events.length ≤ 2 ∧ (∀ e ∈ out.events, e.InRange lim) ∧
    ∀ t, RawEvent.text (.commit t) ∈ out.events →
      t.utf8ByteSize ≤ 123 ∧ t.utf8ByteSize ≤ lim.paragraphBytes := by
  unfold decode at h
  split at h
  · contradiction
  next size =>
    split at h
    · contradiction
    next budget =>
      split at h
      · contradiction
      next r rest ok =>
        split at h
        · next bounds =>
            split at h
            · contradiction
            · dsimp only at h
              split at h
              · next fits =>
                  cases h
                  have n := step_length s r
                  refine ⟨by omega, by omega, ⟨r, rest, ok, bounds.1⟩, ?_, ?_, ?_, ?_⟩
                  · simpa using n.1
                  · simpa using n.2
                  · intro e he
                    obtain ⟨e', _, rfl⟩ := List.mem_map.mp he
                    exact RawEvent.clamp_ok ..
                  · intro t ht
                    obtain ⟨e', he', same⟩ := List.mem_map.mp ht
                    have := clamp_text lim e' t same
                    subst this
                    refine ⟨step_text s r t bounds.2 he', ?_⟩
                    have := List.all_eq_true.mp fits _ he'
                    simpa [textFits] using this
              · contradiction
        · contradiction

/-- What the program gets of a pointer has no stamp. So taps, drags and gestures are measured by the clock of
the program, whatever the record says. -/
theorem decode_unstamped {lim : Limits} {s : State} {b : ByteArray} {out : Step}
    (h : decode lim s b = .ok out) (p : PointerEvent) (mem : RawEvent.pointer p ∈ out.events) :
    p.gestureTimeMs = none := by
  have plain (r : Record) (q : PointerEvent) (m : RawEvent.pointer q ∈ (step s r).events) :
      q.gestureTimeMs = none := by
    unfold step at m
    dsimp only at m
    split at m
    all_goals try (simp only [List.mem_singleton,RawEvent.pointer.injEq,reduceCtorEq] at m; subst m; rfl)
    all_goals try (simp at m; done)
    obtain ⟨e, shape | ⟨⟨t, shape⟩, _⟩⟩ := Keymap.events_shape s.high
      ⟨r.code, r.virtual, r.flags, r.tag == 14, r.again == 1, r.units⟩
    · rw [shape.1] at m; simp at m
    · rw [shape] at m; simp at m
  unfold decode at h
  repeat' split at h
  all_goals try contradiction
  dsimp only at h
  split at h
  · cases h
    obtain ⟨e, he, same⟩ := List.mem_map.mp mem
    cases e with
    | pointer q => cases same; exact plain _ q he
    | window w => cases w <;> cases same
    | _ => cases same
  · contradiction

/-- Only a record about the pointer has a stamp: one event of a pointer or of its wheel. -/
theorem decode_stamped {lim : Limits} {s : State} {b : ByteArray} {out : Step} {t : UInt32}
    (h : decode lim s b = .ok out) (has : stamp? b = some t) :
    (∃ p, out.events = [.pointer p]) ∨ ∃ p, out.events = [.scroll p] := by
  unfold decode at h
  repeat' split at h
  all_goals try contradiction
  rename_i r rest read _ _ checked
  rw [stamp?, read] at has
  have tag : 8 ≤ r.tag.toNat ∧ r.tag.toNat ≤ 13 := by
    refine Classical.byContradiction fun out => ?_
    have beyond : (r.tag < 8 || r.tag > 13) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, gt_iff_lt]
      have : (8 : UInt32).toNat = 8 := rfl
      have : (13 : UInt32).toNat = 13 := rfl
      omega
    have some_ : r.stamp.isSome = true := by rw [show r.stamp = some t from has]; rfl
    simp only [check, beyond, some_, Bool.and_self, ↓reduceIte, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at checked
    repeat' split at checked
    all_goals contradiction
  dsimp only at h
  split at h
  · cases h
    have cases_ : r.tag.toNat = 8 ∨ r.tag.toNat = 9 ∨ r.tag.toNat = 10 ∨ r.tag.toNat = 11 ∨
      r.tag.toNat = 12 ∨ r.tag.toNat = 13 := by omega
    rcases cases_ with eq | eq | eq | eq | eq | eq <;> simp [step, eq, RawEvent.clamp]
  · contradiction

end Event
end LeanGtk.Win
