import LeanGtk.Backend.Mac.PasteboardWork
import LeanGtk.Backend.Mac.Service

/-! # Work of the reader of the service records (Plan.md §4.7, §4.10 B-1, review/PLAN.md §8d; docs/readers-mac.md)

The reader of `Service` with charges in it, in the units of `PasteboardWork`. A record has 128 bytes, so the work is
bounded by a constant. The readers of ordinary input and of a pinch, to which `Service.decode` hands the other tags, are
counted too. A comparison with the only valid record is charged the bytes of building it and of comparing it. -/

namespace LeanGtk.Mac
open Bytes
open LeanGtk.Wayland (Count)
open LeanGtk.Wayland.Count (tick lump Pays)

/-- `Event.parse` with charges. The label is charged when it is copied, for its encoding and for its characters, and the
bytes after it when they are copied and compared with zero. -/
def Event.parseW (lim : Limits) (b : ByteArray) : Count (Event × Reader) := do
  let r := Reader.ofBytes b "AppKit"
  let (tag,r) ← lump 1 r.u32le
  let (code,r) ← lump 1 r.u32le
  let (flags,r) ← lump 1 r.u32le
  let (rep,r) ← lump 1 r.u32le
  let (x,r) ← lump 1 r.i32le
  let (y,r) ← lump 1 r.i32le
  let (dx,r) ← lump 1 r.i32le
  let (dy,r) ← lump 1 r.i32le
  let (scale,r) ← lump 1 r.u32le
  let (precise,r) ← lump 1 r.u32le
  let (length,r) ← lump 1 r.u32le
  let (editor,r) ← lump 1 r.u32le
  tick 10
  if tag == 0 || tag > 16 then throw (.malformed "AppKit" 0 "event tag")
  if code > 65535 || ((tag == 11 || tag == 12) && code ≥ 255) ||
      (tag != 11 && tag != 12 && tag < 14 && code != 0) then throw (.malformed "AppKit" 4 "code")
  if tag < 8 && flags != 0 then throw (.malformed "AppKit" 8 "unexpected modifiers")
  if rep > 1 || (tag != 14 && rep != 0) then throw (.malformed "AppKit" 12 "repeat")
  if tag != 1 && (tag < 8 || tag > 13) && (x != 0 || y != 0) then
    throw (.malformed "AppKit" 16 "unexpected position")
  if tag != 13 && (dx != 0 || dy != 0) then throw (.malformed "AppKit" 24 "unexpected scroll")
  let pointing := 8 ≤ tag && tag ≤ 13
  if pointing && (length == 0 || length > 2 || (length == 2 && editor != 0)) then
    throw (.malformed "AppKit" 40 "time")
  if tag != 1 && scale != 0 then throw (.malformed "AppKit" 32 "unexpected scale")
  if precise > 1 || (tag != 13 && precise != 0) then throw (.malformed "AppKit" 36 "precision")
  if length > 80 || (!pointing && tag != 14 && tag != 15 && length != 0) then
    throw (.malformed "AppKit" 40 "key label length")
  if !pointing && tag != 14 && editor != 0 then throw (.malformed "AppKit" 44 "unexpected editor")
  let length := if pointing then 0 else length
  let editor := if pointing then 0 else editor
  lump 1 (lim.check .paragraphBytes length.toNat)
  let (bytes,r) ← lump 1 (r.bytesN length.toNat)
  tick (2*length.toNat)
  let some label := String.fromUTF8? bytes | throw (.malformed "AppKit" 48 "invalid UTF-8")
  let (padding,r) ← lump 1 (r.bytesN (80 - length.toNat))
  tick (2*(80 - length.toNat))
  if padding.data.any (· != 0) then throw (.malformed "AppKit" (48 + length.toNat) "key padding")
  let m := Event.modifiers flags
  let p : Point := ⟨⟨x.toInt⟩,⟨y.toInt⟩⟩
  let button := if code == 1 then 3 else if code == 2 then 2 else code.toUInt8 + 1
  let pointer := fun a => RawEvent.pointer ⟨a,p,m,none⟩
  tick 8
  if tag == 1 then
    if x < 0 || y < 0 || scale == 0 then throw (.malformed "AppKit" 16 "invalid geometry")
    let side := max x.toInt.toNat y.toInt.toNat
    lump 1 <| lim.check .side ((side + 63) / 64)
    lump 1 <| lim.check .side ((side * scale.toNat + 4095) / 4096)
    let some factor := Scale.ofRat? ((scale.toNat : Rat) / 64)
      | throw (.malformed "AppKit" 32 "invalid backing factor")
    return (⟨.window (.resized ⟨p.x,p.y⟩),some factor,"",0⟩,r)
  if tag == 16 then
    let some (key,held) := Event.modifier? code m | throw (.malformed "AppKit" 4 "not a modifier")
    let down := if code == 63 then flags &&& 0x800000 != 0 else held
    return (⟨.key {physical := code,logical := key,down,modifiers := m},none,"",0⟩,r)
  tick length.toNat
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
    | _ => .key ⟨code,Event.logical code label,tag == 14,m,rep == 1,.plain⟩
  return (⟨raw,none,label,editor⟩,r)

/-- `Event.decode` with charges. -/
def Event.decodeW (lim : Limits) (b : ByteArray) : Count Event := do
  tick 2
  if b.size ≠ 128 then throw (.malformed "AppKit" 0 "expected one 128-byte event")
  else if b.size > lim.displayReply then throw (.limitExceeded .displayReply b.size lim.displayReply)
  else do
    let (e,r) ← Event.parseW lim b
    tick 12
    if r.pos = b.size ∧ e.label.utf8ByteSize ≤ 80 ∧ e.label.utf8ByteSize ≤ lim.paragraphBytes then
      return {e with raw := e.raw.clamp lim}
    else throw (.malformed "AppKit" r.pos "inconsistent event size")

/-- `Magnify.decode` with charges. -/
def Magnify.decodeW (lim : Limits) (b : ByteArray) : Count Magnify.Report := do
  tick 1
  if b.size ≠ 128 then throw (.malformed "AppKit pinch" 0 "expected one event")
  lump 1 (lim.check .displayReply b.size)
  let (tag, r) ← lump 1 (Reader.ofBytes b "AppKit pinch").u32le
  tick 1
  if tag ≠ 22 then throw (.malformed "AppKit pinch" 0 "not a pinch")
  let (phase, r) ← lump 1 r.u32le
  let (_, r) ← lump 1 r.u32le
  let (_, r) ← lump 1 r.u32le
  let (x, r) ← lump 1 r.i32le
  let (y, r) ← lump 1 r.i32le
  let (change, _) ← lump 1 r.i32le
  let out : Magnify.Report := { phase, x, y, change }
  tick 256
  if out.record ≠ b then throw (.malformed "AppKit pinch" 8 "a field that must be zero")
  return out

namespace Service

/-- `decode` with charges. -/
def decodeW (lim : Limits) (b : ByteArray) : Count Input := do
  tick 1
  if b.size != 128 then throw (.malformed "AppKit" 0 "expected one event")
  lump 1 (lim.check .displayReply b.size)
  let (kind,r) ← lump 1 (Bytes.Reader.ofBytes b "AppKit").u32le
  tick 4
  if kind == 23 then
    tick 256
    if b = aboutRecord then return .about
    throw (.malformed "AppKit" 4 "reserved bytes of About")
  if kind == 19 then
    tick 512
    let some on := fullScreen? b | throw (.malformed "AppKit" 4 "invalid full screen report")
    return .fullScreen on
  if kind == 22 then return .magnify (← Magnify.decodeW lim b)
  if kind != 17 && kind != 18 then return .event (← Event.decodeW lim b)
  let (code,r) ← lump 1 r.u32le
  let (lo,r) ← lump 1 r.u32le
  let (hi,r) ← lump 1 r.u32le
  if kind == 17 then
    let revision := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
    tick 1
    if code == 0 || revision == 0 then throw (.malformed "AppKit" 4 "invalid menu address")
    let (x,_) ← lump 1 r.u32le
    tick 3
    let some cause := [Activation.Cause.other,.mouse,.key].find? (causeCode · == x)
      | throw (.malformed "AppKit" 16 "unknown cause of a menu choice")
    tick 256
    if b = menuRecord revision code cause then return .menu revision code (cause := cause)
    throw (.malformed "AppKit" 20 "reserved bytes of a menu choice")
  let (reserved,_) ← lump 1 (r.bytesN 112)
  tick 224
  if reserved.data.any (· != 0) then throw (.malformed "AppKit" 16 "reserved service bytes")
  tick 1
  if code > 7 || lo == 0 || lo > 512 || hi != 0 then
    throw (.malformed "AppKit" 4 "invalid appearance")
  return .appearance {
    dark := code &&& 1 != 0,highContrast := code &&& 2 != 0,reduceMotion := code &&& 4 != 0
    textScale := (lo.toNat : Rat) / 64}

end Service

/-- The counted `Event.parse` gives what `Event.parse` gives. -/
theorem Event.parseW_result (lim : Limits) (b : ByteArray) : (Event.parseW lim b).result = Event.parse lim b := by
  unfold Event.parseW Event.parse
  iterate 12 refine Count.twin_bind rfl fun _ => ?_
  refine Count.twin_tick ?_
  iterate 11 refine Count.twin_ite (fun _ => rfl) fun _ => ?_
  refine Count.twin_bind rfl fun _ => Count.twin_bind rfl fun got => Count.twin_tick ?_
  obtain ⟨bytes,r⟩ := got
  dsimp only
  split
  case h_2 none_ =>
    split
    · exact absurd ‹_› (none_ _)
    · rfl
  case h_1 some_ =>
    rw [some_]
    refine Count.twin_bind rfl fun _ => Count.twin_tick <| Count.twin_ite (fun _ => rfl) fun _ => Count.twin_tick ?_
    refine Count.twin_ite (fun _ => ?_) fun _ => Count.twin_ite (fun _ => ?_) fun _ => Count.twin_tick rfl
    · refine Count.twin_ite (fun _ => rfl) fun _ => Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => ?_
      cases Scale.ofRat? _ <;> rfl
    · cases Event.modifier? _ _ <;> rfl

/-- The counted `Event.decode` gives what `Event.decode` gives. -/
theorem Event.decodeW_result (lim : Limits) (b : ByteArray) : (Event.decodeW lim b).result = Event.decode lim b := by
  unfold Event.decodeW Event.decode
  refine Count.twin_tick <| Count.twin_ite (fun _ => rfl) fun _ => Count.twin_ite (fun _ => rfl) fun _ => ?_
  rw [Count.result_bind,Event.parseW_result]
  cases Event.parse lim b with
  | error => rfl
  | ok x =>
    obtain ⟨e,r⟩ := x
    dsimp only
    show (if _ then _ else _ : Count Event).result = if _ then _ else _
    exact Count.twin_ite (fun _ => rfl) fun _ => rfl

/-- The counted `Magnify.decode` gives what `Magnify.decode` gives. -/
theorem Magnify.decodeW_result (lim : Limits) (b : ByteArray) :
    (Magnify.decodeW lim b).result = Magnify.decode lim b := by
  unfold Magnify.decodeW Magnify.decode
  refine Count.twin_tick <| Count.twin_ite (fun _ => rfl) fun _ => Count.twin_bind rfl fun _ =>
    Count.twin_bind rfl fun _ => Count.twin_tick <| Count.twin_ite (fun _ => rfl) fun _ => ?_
  iterate 6 refine Count.twin_bind rfl fun _ => ?_
  exact Count.twin_tick (Count.twin_ite (fun _ => rfl) fun _ => rfl)

/-- The counted `Service.decode` gives what `Service.decode` gives. -/
theorem Service.decodeW_result (lim : Limits) (b : ByteArray) :
    (Service.decodeW lim b).result = Service.decode lim b := by
  unfold Service.decodeW Service.decode
  refine Count.twin_tick <| Count.twin_ite (fun _ => rfl) fun _ => Count.twin_bind rfl fun _ =>
    Count.twin_bind rfl fun _ => Count.twin_tick <|
    Count.twin_ite (fun _ => Count.twin_tick (Count.twin_ite (fun _ => rfl) fun _ => rfl)) fun _ =>
    Count.twin_ite (fun _ => Count.twin_tick ?_) fun _ =>
    Count.twin_ite (fun _ => Count.twin_bind (Magnify.decodeW_result ..) fun _ => rfl) fun _ =>
    Count.twin_ite (fun _ => Count.twin_bind (Event.decodeW_result ..) fun _ => rfl) fun _ =>
    Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ =>
    Count.twin_ite (fun _ => Count.twin_tick <| Count.twin_ite (fun _ => rfl) fun _ => Count.twin_bind rfl fun x =>
      Count.twin_tick ?_) fun _ => Count.twin_bind rfl fun _ => Count.twin_tick <|
      Count.twin_ite (fun _ => rfl) fun _ => Count.twin_tick <| Count.twin_ite (fun _ => rfl) fun _ => rfl
  · cases Service.fullScreen? b <;> rfl
  · cases found : [Activation.Cause.other,.mouse,.key].find? (causeCode · == x.1) with
    | none => simp only [found]; rfl
    | some => simp only [found]; exact Count.twin_tick (Count.twin_ite (fun _ => rfl) fun _ => rfl)

section Bounds

private theorem Event.parseW_pays (lim : Limits) (b : ByteArray) :
    Pays (Event.parseW lim b) 275 (fun _ => True) (fun _ => 0) := by
  unfold Event.parseW
  iterate 10 refine Pays.next (by omega) fun _ _ => ?_
  refine Pays.next (by omega) fun length _ => Pays.next (by omega) fun _ _ => Pays.tick (by omega) ?_
  iterate 9 refine Pays.ite (fun _ => Pays.throw) fun _ => ?_
  refine Pays.ite (fun _ => Pays.throw) fun short => Pays.ite (fun _ => Pays.throw) fun _ => ?_
  -- A record of the pointer has no text.
  have small (pointing : Bool) : (if pointing then 0 else length.1).toNat ≤ 80 := by
    simp only [Bool.or_eq_true,not_or,decide_eq_true_eq,gt_iff_lt,UInt32.not_lt] at short
    cases pointing with
    | false => exact UInt32.le_iff_toNat_le.mp short.1
    | true => exact Nat.zero_le _
  extract_lets text _
  replace small : text.toNat ≤ 80 := small _
  refine Pays.next (by omega) fun _ _ => Pays.next (by omega) fun _ _ => Pays.tick (by omega) ?_
  split
  · refine Pays.next (by omega) fun _ _ => Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw) fun _ =>
      Pays.tick (by omega) <| Pays.ite (fun _ => Pays.ite (fun _ => Pays.throw) fun _ => Pays.next (by omega)
        fun _ _ => Pays.next (by omega) fun _ _ => ?_) fun _ => Pays.ite (fun _ => ?_) fun _ =>
      Pays.tick (by omega) (Pays.pure trivial (Nat.zero_le _))
    · split
      · exact Pays.pure trivial (Nat.zero_le _)
      · exact Pays.throw
    · split
      · exact Pays.pure trivial (Nat.zero_le _)
      · exact Pays.throw
  · exact Pays.throw

/-- What `Event.decode` may do. -/
theorem Event.decodeW_cost (lim : Limits) (b : ByteArray) : (Event.decodeW lim b).cost ≤ 290 := by
  suffices Pays (Event.decodeW lim b) 290 (fun _ => True) (fun _ => 0) from this.1
  unfold Event.decodeW
  refine Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw) fun _ => Pays.ite (fun _ => Pays.throw) fun _ => ?_
  refine Pays.bind (good := fun _ => True) (left := fun _ => 12) ⟨?_,fun a ok => ⟨trivial,?_⟩⟩ fun _ _ _ =>
    Pays.tick (by omega) <| Pays.ite (fun _ => Pays.pure trivial (Nat.zero_le _)) fun _ => Pays.throw
  · have := (Event.parseW_pays lim b).1; omega
  · have := (Event.parseW_pays lim b).1; dsimp only; omega

/-- What `Magnify.decode` may do. -/
theorem Magnify.decodeW_cost (lim : Limits) (b : ByteArray) : (Magnify.decodeW lim b).cost ≤ 266 := by
  suffices Pays (Magnify.decodeW lim b) 266 (fun _ => True) (fun _ => 0) from this.1
  unfold Magnify.decodeW
  refine Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw) fun _ => Pays.next (by omega) fun _ _ =>
    Pays.next (by omega) fun _ _ => Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw) fun _ => ?_
  iterate 6 refine Pays.next (by omega) fun _ _ => ?_
  exact Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw) fun _ => Pays.pure trivial (Nat.zero_le _)

/-- What `Service.decode` may do with any bytes: a constant. Bytes that are not 128 are refused after one unit. -/
theorem Service.decodeW_cost (lim : Limits) (b : ByteArray) : (Service.decodeW lim b).cost ≤ 520 ∧
    (b.size ≠ 128 → (Service.decodeW lim b).cost = 1) := by
  constructor
  · suffices Pays (Service.decodeW lim b) 520 (fun _ => True) (fun _ => 0) from this.1
    unfold Service.decodeW
    refine Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw) fun _ => Pays.next (by omega) fun _ _ =>
      Pays.next (by omega) fun _ _ => Pays.tick (by omega) <|
      Pays.ite (fun _ => Pays.tick (by omega) <| Pays.ite (fun _ => Pays.pure trivial (Nat.zero_le _))
        fun _ => Pays.throw) fun _ =>
      Pays.ite (fun _ => Pays.tick (by omega) ?_) fun _ =>
      Pays.ite (fun _ => Pays.bind (good := fun _ => True) (left := fun _ => 0)
        (Pays.of (Nat.le_trans (Magnify.decodeW_cost lim b) (by omega)) fun _ _ => trivial)
        fun _ _ _ => Pays.pure trivial (Nat.zero_le _)) fun _ =>
      Pays.ite (fun _ => Pays.bind (good := fun _ => True) (left := fun _ => 0)
        (Pays.of (Nat.le_trans (Event.decodeW_cost lim b) (by omega)) fun _ _ => trivial)
        fun _ _ _ => Pays.pure trivial (Nat.zero_le _)) fun _ =>
      Pays.next (by omega) fun _ _ => Pays.next (by omega) fun _ _ => Pays.next (by omega) fun _ _ =>
      Pays.ite (fun _ => Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw) fun _ => Pays.next (by omega)
        fun _ _ => Pays.tick (by omega) ?_) fun _ => Pays.next (by omega) fun _ _ => Pays.tick (by omega) <|
        Pays.ite (fun _ => Pays.throw) fun _ => Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw)
        fun _ => Pays.pure trivial (Nat.zero_le _)
    · split
      · exact Pays.pure trivial (Nat.zero_le _)
      · exact Pays.throw
    · split
      · exact Pays.tick (by omega) <| Pays.ite (fun _ => Pays.pure trivial (Nat.zero_le _)) fun _ => Pays.throw
      · exact Pays.throw
  · intro other
    unfold Service.decodeW
    rw [Count.cost_bind]
    simp only [tick,bne_iff_ne,ne_eq,other,not_false_eq_true,↓reduceIte]
    rfl

end Bounds

end LeanGtk.Mac
