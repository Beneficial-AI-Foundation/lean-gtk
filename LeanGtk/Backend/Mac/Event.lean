import LeanGtk.Core.Bytes.Reader
import LeanGtk.Core.Scale
import LeanGtk.Event.Input

/-! # AppKit event ABI v1 (Plan.md §3.4, §4.10 B-1/B-6)

See c/macos/lgtk_appkit.h. All fields are little endian. The shim sends no
native pointers or clock. The host must sample time and run stream repair.
Modifier changes use the aggregate flag state, so two simultaneously held
keys for one modifier cannot be distinguished from that state alone.
-/

namespace LeanGtk.Mac
open Bytes

/-- A single native input, its optional backing scale and the original UTF-8
key label. Labels are separate from input-method commits. -/
structure Event where
  raw : RawEvent
  scale : Option Scale := none
  label : String := ""
  /-- For a key that went down: the number of the editor that `lgtk_mac_ime` had set when the shim got the
  key, or 0. With a number the label says only which key it was. The text comes as `Mac.Ime` describes. -/
  editor : UInt32 := 0

namespace Event

private def malformed (pos : Nat) (msg : String) : Error := .malformed "AppKit" pos msg

private def modifiers (flags : UInt32) : Modifiers :=
  {capsLock := flags &&& 0x10000 != 0, shift := flags &&& 0x20000 != 0,
   control := flags &&& 0x40000 != 0, alt := flags &&& 0x80000 != 0,
   «meta» := flags &&& 0x100000 != 0}

private def modifier? (code : UInt32) (m : Modifiers) : Option (LogicalKey × Bool) :=
  match code with
  | 54 | 55 => some (.meta,m.meta)
  | 56 | 60 => some (.shift,m.shift)
  | 57 => some (.capsLock,m.capsLock)
  | 58 | 61 => some (.alt,m.alt)
  | 59 | 62 => some (.control,m.control)
  | 63 => some (.other code,false)
  | _ => none

private def logical (code : UInt32) (s : String) : LogicalKey :=
  match code with
  | 36 | 76 => .enter
  | 48 => .tab
  | 49 => .space
  | 51 => .backspace
  | 53 => .escape
  | 115 => .home
  | 116 => .pageUp
  | 117 => .delete
  | 119 => .end
  | 121 => .pageDown
  | 123 => .left
  | 124 => .right
  | 125 => .down
  | 126 => .up
  | _ =>
    match s.toList with
    | [c] =>
      if 0xf704 ≤ c.toNat && c.toNat ≤ 0xf726 then .function (c.toNat - 0xf703)
      else .character c
    | _ => .other code

private def printable (c : Char) : Bool :=
  c.toNat ≥ 32 && !(127 ≤ c.toNat && c.toNat < 160) &&
    !(0xf700 ≤ c.toNat && c.toNat ≤ 0xf8ff)

/-- Basic key input without an IME. Only printable key presses without
Control or Command produce a text companion. `Mac.Ime.keyEvents` leaves it out for a key with a number. -/
def events (e : Event) : List RawEvent :=
  match e.raw with
  | .key k =>
    if k.down && !k.modifiers.control && !k.modifiers.meta && !e.label.isEmpty &&
        e.label.toList.all printable then [e.raw,.text (.commit e.label)]
    else [e.raw]
  | _ => [e.raw]

private def parse (lim : Limits) (b : ByteArray) : Result (Event × Reader) := do
  let r := Reader.ofBytes b "AppKit"
  let (tag,r) ← r.u32le
  let (code,r) ← r.u32le
  let (flags,r) ← r.u32le
  let (rep,r) ← r.u32le
  let (x,r) ← r.i32le
  let (y,r) ← r.i32le
  let (dx,r) ← r.i32le
  let (dy,r) ← r.i32le
  let (scale,r) ← r.u32le
  let (precise,r) ← r.u32le
  let (length,r) ← r.u32le
  let (editor,r) ← r.u32le
  if tag == 0 || tag > 16 then throw (malformed 0 "event tag")
  if code > 65535 || ((tag == 11 || tag == 12) && code ≥ 255) ||
      (tag != 11 && tag != 12 && tag < 14 && code != 0) then throw (malformed 4 "code")
  if tag < 8 && flags != 0 then throw (malformed 8 "unexpected modifiers")
  if rep > 1 || (tag != 14 && rep != 0) then throw (malformed 12 "repeat")
  if tag != 1 && (tag < 8 || tag > 13) && (x != 0 || y != 0) then
    throw (malformed 16 "unexpected position")
  if tag != 13 && (dx != 0 || dy != 0) then throw (malformed 24 "unexpected scroll")
  if tag != 1 && scale != 0 then throw (malformed 32 "unexpected scale")
  if precise > 1 || (tag != 13 && precise != 0) then throw (malformed 36 "precision")
  if length > 80 || (tag != 14 && tag != 15 && length != 0) then
    throw (malformed 40 "key label length")
  if tag != 14 && editor != 0 then throw (malformed 44 "unexpected editor")
  lim.check .paragraphBytes length.toNat
  let (bytes,r) ← r.bytesN length.toNat
  let some label := String.fromUTF8? bytes | throw (malformed 48 "invalid UTF-8")
  let (padding,r) ← r.bytesN (80 - length.toNat)
  if padding.data.any (· != 0) then throw (malformed (48 + length.toNat) "key padding")
  let m := modifiers flags
  let p : Point := ⟨⟨x.toInt⟩,⟨y.toInt⟩⟩
  let button := if code == 1 then 3 else if code == 2 then 2 else code.toUInt8 + 1
  let pointer := fun a => RawEvent.pointer ⟨a,p,m,none⟩
  if tag == 1 then
    if x < 0 || y < 0 || scale == 0 then throw (malformed 16 "invalid geometry")
    let side := max x.toInt.toNat y.toInt.toNat
    lim.check .side ((side + 63) / 64)
    lim.check .side ((side * scale.toNat + 4095) / 4096)
    let some factor := Scale.ofRat? ((scale.toNat : Rat) / 64)
      | throw (malformed 32 "invalid backing factor")
    return (⟨.window (.resized ⟨p.x,p.y⟩),some factor,"",0⟩,r)
  if tag == 16 then
    let some (key,held) := modifier? code m | throw (malformed 4 "not a modifier")
    let down := if code == 63 then flags &&& 0x800000 != 0 else held
    return (⟨.key {physical := code,logical := key,down,modifiers := m},none,"",0⟩,r)
  let raw : RawEvent := match tag with
    | 2 => .window (.focus true)
    | 3 => .window (.focus false)
    | 4 => .window .closeRequested
    | 5 => .window .mapped
    | 6 => .window .unmapped
    | 7 => .window .expose
    | 8 => pointer .enter
    | 9 => pointer .leave
    | 10 => pointer .move
    | 11 => pointer (.down button)
    | 12 => pointer (.up button)
    | 13 => .scroll ⟨p,⟨⟨-dx.toInt⟩,⟨-dy.toInt⟩⟩,m,precise == 1⟩
    | _ => .key ⟨code,logical code label,tag == 14,m,rep == 1,.plain⟩
  return (⟨raw,none,label,editor⟩,r)

/-- Decode exactly one 128-byte record. Check frame size and budget
before entering the reader, then require exhaustion of the field layout. -/
def decode (lim : Limits) (b : ByteArray) : Result Event :=
  if b.size ≠ 128 then .error (malformed 0 "expected one 128-byte event")
  else if b.size > lim.displayReply then .error (.limitExceeded .displayReply b.size lim.displayReply)
  else match parse lim b with
    | .error err => .error err
    | .ok (e,r) =>
      if r.pos = b.size ∧ e.label.utf8ByteSize ≤ 80 ∧ e.label.utf8ByteSize ≤ lim.paragraphBytes then
        .ok {e with raw := e.raw.clamp lim}
      else .error (malformed r.pos "inconsistent event size")

/-- The field reader reached the end of this exact input. -/
def Consumed (lim : Limits) (b : ByteArray) : Prop :=
  ∃ v r, parse lim b = .ok (v,r) ∧ r.pos = b.size

/-- Successful decoding consumes the whole input, bounds the native label
and returns only coordinates inside the configured range. -/
theorem decode_ok {lim : Limits} {b : ByteArray} {e : Event} (h : decode lim b = .ok e) :
    b.size = 128 ∧ b.size ≤ lim.displayReply ∧
    Consumed lim b ∧
    e.label.utf8ByteSize ≤ 80 ∧ e.label.utf8ByteSize ≤ lim.paragraphBytes ∧
    e.raw.InRange lim := by
  unfold decode at h
  split at h
  · contradiction
  next size =>
    split at h
    · contradiction
    next budget =>
      split at h
      · contradiction
      next v r ok =>
        split at h
        · next bounds =>
            cases h
            exact ⟨by omega,by omega,⟨v,r,ok,bounds.1⟩,bounds.2.1,bounds.2.2,RawEvent.clamp_ok ..⟩
        · contradiction

end Event
end LeanGtk.Mac
