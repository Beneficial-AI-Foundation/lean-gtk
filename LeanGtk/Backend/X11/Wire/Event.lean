import LeanGtk.Backend.X11.Wire.Reply

/-! # X11 core and generic event decoding (Plan.md §3.4, §4.10 B-1)

Layouts follow [Events in Appendix B of the core protocol](https://www.x.org/releases/X11R7.7/doc/xproto/x11protocol.html)
and [XGE](https://www.x.org/Development/Documentation/XGE/).
These are wire values. Coordinate clamping, window ownership, key translation
and filtering of synthetic and unknown inputs belong to the backend (B-6).
-/

namespace LeanGtk.X11.Wire

open Bytes

/-- Common pointer sample. Server time wraps and must not replace the host clock.
Coordinates are signed even when the pointer lies outside the window. -/
structure EventLocation where
  time : UInt32
  root : UInt32
  event : UInt32
  child : UInt32
  rootX : Int16
  rootY : Int16
  x : Int16
  y : Int16
  state : UInt16
  deriving Repr, DecidableEq

/-- A rectangle in an exposure notification. -/
structure Exposure where
  x : UInt16
  y : UInt16
  width : UInt16
  height : UInt16
  deriving Repr, DecidableEq

/-- Window position, inner dimensions and border width. -/
structure WindowGeometry where
  x : Int16
  y : Int16
  width : UInt16
  height : UInt16
  border : UInt16
  deriving Repr, DecidableEq

/-- Preserve all twenty bytes in the sender's declared format. The common
format-32 case exposes all five words for window-manager protocol messages. -/
inductive ClientData where
  | bytes (data : ByteArray)
  | shorts (data : Array UInt16)
  | words (a b c d e : UInt32)

/-- Wire bytes occupied by a decoded client message payload. -/
def ClientData.size : ClientData → Nat
  | .bytes b => b.size
  | .shorts a => 2 * a.size
  | .words .. => 20

/-- All core event families. IDs, masks, atoms and timestamps keep their wire
widths. Unknown fixed extensions and XGE carry opaque data for later dispatch. -/
inductive EventData where
  | key (down : Bool) (keycode : UInt8) (location : EventLocation) (sameScreen : Bool)
  | button (down : Bool) (button : UInt8) (location : EventLocation) (sameScreen : Bool)
  | motion (hint : Bool) (location : EventLocation) (sameScreen : Bool)
  | crossing (enter : Bool) (detail mode : UInt8) (location : EventLocation) (sameScreen focus : Bool)
  | focus (incoming : Bool) (window : UInt32) (detail mode : UInt8)
  | keymap (keys : ByteArray)
  | expose (window : UInt32) (rect : Exposure) (count : UInt16)
  | graphicsExposure (drawable : UInt32) (rect : Exposure) (minor count : UInt16) (major : UInt8)
  | noExposure (drawable : UInt32) (minor : UInt16) (major : UInt8)
  | visibility (window : UInt32) (state : UInt8)
  | create (parent window : UInt32) (geometry : WindowGeometry) (overrideRedirect : Bool)
  | destroy (event window : UInt32)
  | unmap (event window : UInt32) (fromConfigure : Bool)
  | map (event window : UInt32) (overrideRedirect : Bool)
  | mapRequest (parent window : UInt32)
  | reparent (event window parent : UInt32) (x y : Int16) (overrideRedirect : Bool)
  | configure (event window above : UInt32) (geometry : WindowGeometry) (overrideRedirect : Bool)
  | configureRequest (parent window sibling : UInt32) (geometry : WindowGeometry)
      (stackMode : UInt8) (valueMask : UInt16)
  | gravity (event window : UInt32) (x y : Int16)
  | resizeRequest (window : UInt32) (width height : UInt16)
  | circulate (request : Bool) (event window : UInt32) (bottom : Bool)
  | property (window atom time : UInt32) (deleted : Bool)
  | selectionClear (time owner selection : UInt32)
  | selectionRequest (time owner requestor selection target property : UInt32)
  | selectionNotify (time requestor selection target property : UInt32)
  | colormap (window colormap : UInt32) (newMap installed : Bool)
  | clientMessage (window typeAtom : UInt32) (data : ClientData)
  | mapping (request firstKeycode count : UInt8)
  | generic (extension : UInt8) (eventType : UInt16) (fields : ByteArray)
  | unknown (detail : UInt8) (fields : ByteArray)

/-- Packet metadata and body. KeymapNotify carries key bits instead of a sequence. -/
structure ServerEvent where
  code : UInt8
  sent : Bool
  sequence : Option UInt16
  data : EventData

/-- Return the event code and SendEvent flag only for event packets. -/
def PacketKind.eventHeader? : PacketKind → Option (UInt8 × Bool)
  | .event code sent => some (code,sent)
  | .generic sent => some (35,sent)
  | .error | .reply => none

namespace ServerEvent

/-- Logical wire footprint. XGE fields start directly after the ten-byte header,
including any extension-defined fields within the first 32 bytes. -/
def size (e : ServerEvent) : Nat :=
  match e.data with
  | .generic _ _ b => 10 + b.size
  | .unknown _ b => 4 + b.size
  | .keymap b => 1 + b.size
  | .clientMessage _ _ d => 12 + d.size
  | _ => 32

private def check (b : Bool) (message : String) : Decoder Unit := fun r =>
  if b then .ok ((),r) else .error (.malformed r.source r.pos message)

private def skip (n : Nat) : Decoder Unit := fun r => r.skip n

private def bytes (n : Nat) : Decoder ByteArray := fun r => r.bytesN n

private def flag : Decoder Bool := do
  let v ← Reader.u8
  check (v ≤ 1) "invalid event boolean"
  return v == 1

private def location : Decoder EventLocation := do
  return ⟨← Reader.u32le, ← Reader.u32le, ← Reader.u32le, ← Reader.u32le,
    ← Reader.i16le, ← Reader.i16le, ← Reader.i16le, ← Reader.i16le, ← Reader.u16le⟩

private def exposure : Decoder Exposure := do
  return ⟨← Reader.u16le, ← Reader.u16le, ← Reader.u16le, ← Reader.u16le⟩

private def geometry : Decoder WindowGeometry := do
  return ⟨← Reader.i16le, ← Reader.i16le, ← Reader.u16le, ← Reader.u16le, ← Reader.u16le⟩

private def client (format : UInt8) : Decoder ClientData := do
  match format with
  | 8 => return .bytes (← bytes 20)
  | 16 =>
    let mut values := #[]
    for _ in [0:10] do
      values := values.push (← Reader.u16le)
    return .shorts values
  | 32 =>
    return .words (← Reader.u32le) (← Reader.u32le) (← Reader.u32le)
      (← Reader.u32le) (← Reader.u32le)
  | _ => throw (.protocol "X11" "invalid ClientMessage format")

private def input (code d : UInt8) : Decoder EventData := do
  let loc ← location
  match code with
  | 2 | 3 =>
    check (d ≥ 8) "invalid event keycode"
    return .key (code == 2) d loc (← flag)
  | 4 | 5 =>
    check (d != 0) "invalid event button"
    return .button (code == 4) d loc (← flag)
  | 6 =>
    check (d ≤ 1) "invalid motion detail"
    return .motion (d == 1) loc (← flag)
  | _ =>
    let mode ← Reader.u8
    let bits ← Reader.u8
    check (d ≤ 4 && mode ≤ 2) "invalid crossing detail or mode"
    return .crossing (code == 7) d mode loc (bits &&& 2 != 0) (bits &&& 1 != 0)

-- The framer has already isolated exactly 32 bytes for a fixed-size event.
-- Unused trailing bytes are ignored and need not be zero.
private def fixed (code d : UInt8) : Decoder EventData := do
  match code with
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 => input code d
  | 9 | 10 =>
    let window ← Reader.u32le
    let mode ← Reader.u8
    check (d ≤ 7 && mode ≤ 3) "invalid focus detail or mode"
    return .focus (code == 9) window d mode
  | 12 => return .expose (← Reader.u32le) (← exposure) (← Reader.u16le)
  | 13 =>
    return .graphicsExposure (← Reader.u32le) (← exposure) (← Reader.u16le)
      (← Reader.u16le) (← Reader.u8)
  | 14 => return .noExposure (← Reader.u32le) (← Reader.u16le) (← Reader.u8)
  | 15 =>
    let window ← Reader.u32le
    let state ← Reader.u8
    check (state ≤ 2) "invalid visibility state"
    return .visibility window state
  | 16 => return .create (← Reader.u32le) (← Reader.u32le) (← geometry) (← flag)
  | 17 => return .destroy (← Reader.u32le) (← Reader.u32le)
  | 18 => return .unmap (← Reader.u32le) (← Reader.u32le) (← flag)
  | 19 => return .map (← Reader.u32le) (← Reader.u32le) (← flag)
  | 20 => return .mapRequest (← Reader.u32le) (← Reader.u32le)
  | 21 =>
    return .reparent (← Reader.u32le) (← Reader.u32le) (← Reader.u32le)
      (← Reader.i16le) (← Reader.i16le) (← flag)
  | 22 =>
    return .configure (← Reader.u32le) (← Reader.u32le) (← Reader.u32le)
      (← geometry) (← flag)
  | 23 =>
    check (d ≤ 4) "invalid stack mode"
    return .configureRequest (← Reader.u32le) (← Reader.u32le) (← Reader.u32le)
      (← geometry) d (← Reader.u16le)
  | 24 => return .gravity (← Reader.u32le) (← Reader.u32le) (← Reader.i16le) (← Reader.i16le)
  | 25 => return .resizeRequest (← Reader.u32le) (← Reader.u16le) (← Reader.u16le)
  | 26 | 27 =>
    let event ← Reader.u32le
    let window ← Reader.u32le
    skip 4
    return .circulate (code == 27) event window (← flag)
  | 28 => return .property (← Reader.u32le) (← Reader.u32le) (← Reader.u32le) (← flag)
  | 29 => return .selectionClear (← Reader.u32le) (← Reader.u32le) (← Reader.u32le)
  | 30 =>
    return .selectionRequest (← Reader.u32le) (← Reader.u32le) (← Reader.u32le)
      (← Reader.u32le) (← Reader.u32le) (← Reader.u32le)
  | 31 =>
    return .selectionNotify (← Reader.u32le) (← Reader.u32le) (← Reader.u32le)
      (← Reader.u32le) (← Reader.u32le)
  | 32 =>
    return .colormap (← Reader.u32le) (← Reader.u32le) (← flag) (← flag)
  | 33 => return .clientMessage (← Reader.u32le) (← Reader.u32le) (← client d)
  | 34 =>
    let request ← Reader.u8
    check (request ≤ 2) "invalid mapping request"
    return .mapping request (← Reader.u8) (← Reader.u8)
  | _ => return .unknown d (← bytes 28)

private def body (code d : UInt8) : Decoder EventData := do
  match code with
  | 11 =>
    skip 1
    return .keymap (← bytes 31)
  | 35 =>
    skip 8
    let subtype ← Reader.u16le
    let r ← get
    return .generic d subtype (← bytes r.remaining)
  | _ =>
    skip 4
    fixed code d

/-- Read one event from a stream. Use Packet.inspect first for incremental input.
Replies and errors are rejected. Unrecognized fixed extensions remain distinct
from core events so the translator can ignore them without losing alignment. -/
def read (lim : Limits) : Decoder ServerEvent := fun r =>
  match Packet.read lim r with
  | .error e => .error e
  | .ok (p,s) =>
    match p.kind.eventHeader? with
    | none => .error (.malformed r.source r.pos "expected X11 event")
    | some (code,sent) =>
      match body code p.detail p.window with
      | .error e => .error e
      | .ok (data,_) =>
        let e := ServerEvent.mk code sent p.sequence? data
        if e.size == p.size then .ok (e,s)
        else .error (.malformed r.source r.pos "inconsistent event size")

private theorem fixed_extension (code d : UInt8) (high : 64 ≤ code) :
    fixed code d = (do return .unknown d (← bytes 28)) := by
  unfold fixed
  split <;> first | rfl | exact absurd high (by decide)

/-- An extension code above the core range has a fixed 32-byte envelope.
The synthetic bit and serial are the header's own, and the 28 bytes passed
to the extension are exactly those after the four-byte event header. -/
theorem read_extension {lim : Limits} {r t : Reader} {e : ServerEvent} {detail : UInt8}
    {data : ByteArray} (ok : read lim r = .ok (e,t)) (high : 64 ≤ e.code)
    (shape : e.data = .unknown detail data) :
    r.Step 32 t ∧ ∃ p a b, Packet.read lim r = .ok (p,t) ∧
      p.kind = .event e.code e.sent ∧ e.sequence = some p.sequence ∧ p.detail = detail ∧
      p.window.skip 4 = .ok ((),a) ∧ a.bytesN 28 = .ok (data,b) ∧ b.pos = b.stop := by
  unfold read at ok
  split at ok <;> try contradiction
  rename_i p next frame
  split at ok <;> try contradiction
  rename_i code sent header
  split at ok <;> try contradiction
  rename_i value tail parsed
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i size
  cases ok
  change 64 ≤ code at high
  change value = _ at shape
  subst value
  have tag : p.kind = .event code sent := by
    cases h : p.kind <;> simp [h,PacketKind.eventHeader?] at header
    · obtain ⟨rfl,rfl⟩ := header; rfl
    · obtain ⟨rfl,_⟩ := header; exact absurd high (by decide)
  have seq : p.sequence? = some p.sequence := by
    unfold Packet.sequence?
    rw [tag]
    have ne : code ≠ 11 := by rintro rfl; exact absurd high (by decide)
    split <;> simp_all
  have normal : body code p.detail = (do skip 4; return .unknown p.detail (← bytes 28)) := by
    unfold body
    split <;> first | exact absurd high (by decide) | rw [fixed_extension _ _ high]
  rw [normal] at parsed
  simp only [skip,bytes,bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure] at parsed
  split at parsed <;> try contradiction
  rename_i x head
  obtain ⟨⟨⟩,a⟩ := x
  dsimp only at parsed
  split at parsed <;> try contradiction
  rename_i pair get
  obtain ⟨buf,b⟩ := pair
  cases parsed
  have bound := Packet.inspect_ok (Packet.read_ok frame)
  have n := (Reader.bytesN_step get).remaining
  have first := (Reader.skip_step head).remaining
  have len := bound.2.2.2.2.1
  have width := (Reader.bytesN_ok get).1
  simp only [ServerEvent.size,beq_iff_eq,width] at size
  refine ⟨by have step := bound.1; rw [← size] at step; exact step,p,a,b,frame,tag,seq,rfl,head,get,?_⟩
  have := b.pos_le_stop
  simp only [Reader.remaining] at n first len
  omega

/-- Decode one event in a buffer, rejecting trailing bytes. -/
def decode (lim : Limits) (input : ByteArray) : Result ServerEvent :=
  Packet.exactBuffer (read lim) input

end ServerEvent
end LeanGtk.X11.Wire
