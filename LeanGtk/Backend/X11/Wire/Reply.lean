import LeanGtk.Backend.X11.Wire.RandRReply
import LeanGtk.Backend.X11.Wire.ShmReply
import LeanGtk.Backend.X11.Wire.PresentReply
import LeanGtk.Backend.X11.Wire.Xkb
import LeanGtk.Backend.X11.XkbMap

/-! # Incremental X11 framing and typed replies (Plan.md §3.4, §4.10 B-1)

[Core protocol](https://www.x.org/releases/X11R7.7/doc/xproto/x11protocol.html),
[Generic Events](https://www.x.org/Development/Documentation/XGE/) and
[BIG-REQUESTS](https://www.x.org/releases/X11R7.7/doc/bigreqsproto/bigreq.html).
A reply carries a sequence number but no request opcode. The caller chooses
the expected layout from its own outstanding-request table.
-/

namespace LeanGtk.X11.Wire

open Bytes

/-- The response type, stripping the synthetic bit only from events. -/
inductive PacketKind where
  | error
  | reply
  | event (code : UInt8) (sent : Bool)
  | generic (sent : Bool)
  deriving Repr, DecidableEq

/-- A zero-copy bounded view of one complete response, including its header. -/
structure Packet where
  kind : PacketKind
  detail : UInt8
  sequence : UInt16
  extraWords : Nat
  window : Reader

/-- An incomplete input leaves its original cursor untouched. Retain its bytes
and append at least the requested amount before inspecting again. -/
inductive Progress where
  | need (missing : Nat)
  | ready (packet : Packet) (next : Reader)

namespace Packet

/-- KeymapNotify uses sequence-number bytes for its key bitmap. -/
def sequence? (p : Packet) : Option UInt16 :=
  match p.kind with
  | .event 11 _ => none
  | _ => some p.sequence

/-- Wire length in bytes. Only replies and generic events have an extension. -/
def size (p : Packet) : Nat := 32 + 4 * p.extraWords

private structure Head where
  kind : PacketKind
  detail : UInt8
  sequence : UInt16
  extraWords : Nat

private def header (r : Reader) := r.take 8 fun s h =>
  let tag := s.byte 0 (by omega)
  let code := tag &&& 0x7f
  let sent := tag ≥ 128
  let kind := match tag with
    | 0 => PacketKind.error
    | 1 => .reply
    | _ => if code == 35 then .generic sent else .event code sent
  let words := match kind with
    | .reply | .generic _ =>
      ((s.advance 4 (by omega)).le32 (by simp [Reader.advance]; omega)).toNat
    | _ => 0
  Head.mk kind (s.byte 1 (by omega))
    ((s.advance 2 (by omega)).le16 (by simp [Reader.advance]; omega)) words

private def frame (lim : Limits) (r : Reader) (h : Head) : Result Progress :=
  let n := 32 + 4 * h.extraWords
  if n > lim.displayReply then .error (.limitExceeded .displayReply n lim.displayReply)
  else if r.remaining < n then .ok (.need (n - r.remaining))
  else match r.slice n with
  | .error e => .error e
  | .ok (window,next) => .ok (.ready ⟨h.kind,h.detail,h.sequence,h.extraWords,window⟩ next)

/-- Inspect one response prefix. Once eight bytes are present, reject oversized
lengths immediately, even if the peer has supplied none of the declared body.
The limit applies per packet, so a single input may hold many complete packets. -/
def inspect (lim : Limits) (r : Reader) : Result Progress :=
  if 32 > lim.displayReply then .error (.limitExceeded .displayReply 32 lim.displayReply)
  else if r.remaining < 8 then .ok (.need (8 - r.remaining))
  else match header r with
  | .error e => .error e
  | .ok (h,_) =>
    match h.kind with
    | .event 0 _ | .event 1 _ => .error (.malformed r.source r.pos "invalid X11 event tag")
    | _ => frame lim r h

/-- Cursor facts for either outcome of inspection. -/
def Valid (lim : Limits) (r : Reader) : Progress → Prop
  | .need n => 0 < n ∧ r.remaining + n ≤ lim.displayReply
  | .ready p s =>
    r.Step p.size s ∧ p.window.bytes = r.bytes ∧ p.window.pos = r.pos ∧
    p.window.stop = s.pos ∧ p.window.remaining = p.size ∧
    32 ≤ p.size ∧ p.size ≤ lim.displayReply ∧ s.remaining < r.remaining

private theorem frame_ok {lim : Limits} {r : Reader} {hd : Head} {out : Progress}
    (h : frame lim r hd = .ok out) : Valid lim r out := by
  unfold frame at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · cases h; simp only [Valid]; omega
  split at h
  · contradiction
  next sub s hs =>
    cases h
    have step := Reader.slice_step hs
    obtain ⟨bytes,_,pos,stop,_,len⟩ := Reader.slice_ok hs
    obtain ⟨fits,drop⟩ := step.remaining
    exact ⟨step,bytes,pos,stop.trans step.pos.symm,len,by simp [size],by
      simp only [size]; omega,by omega⟩

/-- The need count fits the budget, and ready slices make strict progress. -/
theorem inspect_ok {lim : Limits} {r : Reader} {out : Progress}
    (h : inspect lim r = .ok out) : Valid lim r out := by
  unfold inspect at h
  split at h
  · contradiction
  split at h
  · cases h; simp only [Valid]; omega
  split at h
  · contradiction
  split at h <;> first | contradiction | exact frame_ok h

/-- The little-endian count at bytes four through seven of a reply header.
An event or error header has no reply word count. -/
def replyWords (r : Reader) : Option Nat :=
  match header r with
  | .ok (h,_) => if h.kind = .reply then some h.extraWords else none
  | .error _ => none

/-- With fewer than eight bytes the caller must complete the header first. -/
theorem inspect_short {lim : Limits} {r : Reader} (room : 32 ≤ lim.displayReply)
    (short : r.remaining < 8) : inspect lim r = .ok (.need (8 - r.remaining)) := by
  simp [inspect,short,Nat.not_lt.mpr room]

/-- Reject oversized reply announcements before requesting or slicing any
body bytes. Otherwise ask for exactly the missing suffix of this packet. -/
theorem inspect_reply {lim : Limits} {r : Reader} {words : Nat} (room : 32 ≤ lim.displayReply)
    (full : 8 ≤ r.remaining) (count : replyWords r = some words) :
    let n := 32 + 4 * words
    (lim.displayReply < n → inspect lim r = .error (.limitExceeded .displayReply n lim.displayReply)) ∧
    (n ≤ lim.displayReply → r.remaining < n → inspect lim r = .ok (.need (n - r.remaining))) := by
  unfold replyWords at count
  split at count <;> try contradiction
  rename_i h t parsed
  split at count <;> try contradiction
  rename_i kind
  cases count
  simp only [inspect,Nat.not_lt.mpr room,Nat.not_lt.mpr full,↓reduceIte,parsed,kind,frame]
  constructor
  · intro large; rw [ite_eq_left large]
  · intro fits short; rw [ite_eq_right (Nat.not_lt.mpr fits),ite_eq_left short]

/-- Decode from a stream known to be complete. Convert truncation into an error. -/
def read (lim : Limits) : Decoder Packet := fun r =>
  match inspect lim r with
  | .error e => .error e
  | .ok (.need n) => .error (r.eof (r.remaining + n))
  | .ok (.ready p s) => .ok (p,s)

/-- Connect a complete read to the same inspect result. -/
theorem read_ok {lim : Limits} {r s : Reader} {p : Packet} (h : read lim r = .ok (p,s)) :
    inspect lim r = .ok (.ready p s) := by
  unfold read at h
  split at h <;> try contradiction
  cases h
  assumption

/-- Decode a single response and reject any trailing bytes. -/
def exactBuffer {α : Type} (readOne : Decoder α) (input : ByteArray) : Result α :=
  match readOne (Reader.ofBytes input "X11") with
  | .error e => .error e
  | .ok (x,r) =>
    if r.atEnd then .ok x else .error (.malformed r.source r.pos "trailing X11 bytes")

/-- A successful exact decode also succeeds on the streaming path at EOF. -/
theorem exact_ok {α : Type} {readOne : Decoder α} {input : ByteArray} {x : α}
    (h : exactBuffer readOne input = .ok x) :
    ∃ s, readOne (Reader.ofBytes input "X11") = .ok (x,s) ∧ s.pos = s.stop := by
  unfold exactBuffer at h
  split at h
  · contradiction
  next a s read =>
    split at h
    · rename_i done
      cases h
      exact ⟨s,read,Nat.le_antisymm s.pos_le_stop (of_decide_eq_true done)⟩
    · contradiction

end Packet

/-- Expected response, including the key count from GetKeyboardMapping. -/
inductive ReplyKind where
  | getWindowAttributes | getGeometry | queryTree
  | internAtom | getAtomName | getProperty | listProperties | getSelectionOwner
  | grabPointer | grabKeyboard | queryPointer | translateCoordinates | getInputFocus
  | queryKeymap | getKeyboardMapping (count : UInt8) | getModifierMapping
  | getImage | queryBestSize | queryExtension | bigRequestsEnable
  | randr (kind : RandR.Expected)
  | shmVersion
  | presentVersion
  | xkbVersion
  /-- The key symbols of `XkbGetMap`, for a setup with this range of keycodes. -/
  | keySymbols (first last : UInt8)
  deriving Repr, DecidableEq

/-- Window state and event masks returned by GetWindowAttributes. -/
structure WindowAttributes where
  backingStore : UInt8
  visual : UInt32
  classTag : UInt16
  bitGravity : UInt8
  windowGravity : UInt8
  backingPlanes : UInt32
  backingPixel : UInt32
  saveUnder : Bool
  mapInstalled : Bool
  mapState : UInt8
  overrideRedirect : Bool
  colormap : UInt32
  allEventMasks : UInt32
  yourEventMask : UInt32
  doNotPropagate : UInt16

/-- Typed core and extension responses. Opaque byte sequences are preserved,
including arbitrary property values. Text conversion belongs to higher layers. -/
inductive ReplyData where
  | windowAttributes (attrs : WindowAttributes)
  | geometry (depth : UInt8) (root : UInt32) (x y : Int16) (width height border : UInt16)
  | tree (root parent : UInt32) (children : Array UInt32)
  | atom (id : UInt32)
  | atomName (name : ByteArray)
  | property (format : UInt8) (typeAtom bytesAfter : UInt32) (bytes : ByteArray)
  | properties (ids : Array UInt32)
  | selectionOwner (window : UInt32)
  | pointerGrab (status : UInt8)
  | keyboardGrab (status : UInt8)
  | pointer (sameScreen : Bool) (root child : UInt32) (rootX rootY x y : Int16) (mask : UInt16)
  | translated (sameScreen : Bool) (child : UInt32) (x y : Int16)
  | inputFocus (revert : UInt8) (focus : UInt32)
  | keymap (bitmap : ByteArray)
  | keyboardMapping (perKeycode : UInt8) (keysyms : Array UInt32)
  | modifierMapping (perModifier : UInt8) (keycodes : ByteArray)
  | image (depth : UInt8) (visual : UInt32) (pixels : ByteArray)
  | bestSize (width height : UInt16)
  | extension (present : Bool) (opcode firstEvent firstError : UInt8)
  | bigRequests (maxWords : UInt32)
  | randr (data : RandR.Response)
  | shm (version : Shm.Version)
  | present (version : PresentExt.Version)
  | xkb (version : Xkb.Version)
  /-- The answer to `XkbGetMap`, or the size in bytes of one that its decoder refused. The program can
  go on without it, so a refusal is no error of the stream. -/
  | keySymbols (map : Except Nat XkbMap.SymMap)

/-- Reply including the low sixteen bits of the server sequence. -/
structure Reply where
  sequence : UInt16
  data : ReplyData

namespace Reply

/-- Complete wire footprint including pad bytes and the fixed prefix. -/
def size (x : Reply) : Nat :=
  match x.data with
  | .randr (.monitors snap) =>
    snap.monitors.foldl (fun n m => n + 24 + 4*m.outputs.size) 32
  | .windowAttributes _ => 44
  | .tree _ _ a | .properties a | .keyboardMapping _ a => 32 + 4 * a.size
  | .atomName a | .property _ _ _ a => 32 + a.size + pad4 a.size
  | .keymap a => 8 + a.size
  | .modifierMapping _ a | .image _ _ a => 32 + a.size
  | .keySymbols (.ok map) => 40 + map.wireSize
  | .keySymbols (.error n) => n
  | _ => 32

private def check (b : Bool) (msg : String) : Decoder Unit := fun r =>
  if b then .ok ((),r) else .error (.malformed r.source r.pos msg)

private def skip (n : Nat) : Decoder Unit := fun r => r.skip n

private def bytes (n : Nat) : Decoder ByteArray := fun r => r.bytesN n

private def flag : Decoder Bool := do
  let x ← Reader.u8
  check (x ≤ 1) "invalid reply boolean"
  return x == 1

private def words (count : Nat) : Decoder (Array UInt32) := do
  let r ← get
  check (4 * count == r.remaining) "reply word count mismatch"
  let mut a := #[]
  for _ in [0:count] do
    a := a.push (← Reader.u32le)
  return a

private def attributes (backing : UInt8) : Decoder WindowAttributes := do
  let visual ← Reader.u32le
  let tag ← Reader.u16le
  check (backing ≤ 2 && (tag == 1 || tag == 2)) "invalid window attributes"
  let bit ← Reader.u8
  let win ← Reader.u8
  let planes ← Reader.u32le
  let pixel ← Reader.u32le
  let save ← flag
  let installed ← flag
  let state ← Reader.u8
  check (state ≤ 2) "invalid map state"
  let a : WindowAttributes := ⟨backing,visual,tag,bit,win,planes,pixel,save,installed,state,
    ← flag,← Reader.u32le,← Reader.u32le,← Reader.u32le,← Reader.u16le⟩
  skip 2
  return a

private def property (lim : Limits) (format : UInt8) : Decoder ReplyData := do
  let atom ← Reader.u32le
  let after ← Reader.u32le
  let count ← Reader.u32le
  skip 12
  if format == 0 then
    check (atom == 0 && count == 0 && after == 0) "invalid absent property"
  else
    check (atom != 0 && (format == 8 || format == 16 || format == 32)) "invalid property format"
  let n := count.toNat * (format.toNat / 8)
  return .property format atom after (← paddedField lim n)

/-- The key symbols after the first eight bytes, or the size of a reply that `XkbMap.replyBody`
refuses. Either way the whole window is read. -/
private def symbols (lim : Limits) (first last : UInt8) : Decoder (Except Nat XkbMap.SymMap) :=
  fun r => match XkbMap.replyBody lim first last r with
  | .ok (map,s) => .ok (.ok map,s)
  | .error _ => (r.skip r.remaining).map fun x => (.error (8 + r.remaining),x.2)

private def body (lim : Limits) (kind : ReplyKind) (d : UInt8) : Decoder ReplyData := do
  skip 8
  match kind with
  | .randr expected => return .randr (← RandR.replyBody lim expected)
  | .shmVersion => return .shm (← Shm.replyBody d)
  | .presentVersion => return .present (← PresentExt.replyBody)
  | .xkbVersion => return .xkb (← Xkb.replyBody d)
  | .keySymbols first last => return .keySymbols (← symbols lim first last)
  | .getWindowAttributes => return .windowAttributes (← attributes d)
  | .getGeometry =>
    let result := ReplyData.geometry d (← Reader.u32le) (← Reader.i16le) (← Reader.i16le)
      (← Reader.u16le) (← Reader.u16le) (← Reader.u16le)
    skip 10
    return result
  | .queryTree =>
    let root ← Reader.u32le
    let parent ← Reader.u32le
    let count ← Reader.u16le
    skip 14
    return .tree root parent (← words count.toNat)
  | .internAtom =>
    let atom ← Reader.u32le
    skip 20
    return .atom atom
  | .getAtomName =>
    let n ← Reader.u16le
    skip 22
    return .atomName (← paddedField lim n.toNat)
  | .getProperty => property lim d
  | .listProperties =>
    let n ← Reader.u16le
    skip 22
    return .properties (← words n.toNat)
  | .getSelectionOwner =>
    let owner ← Reader.u32le
    skip 20
    return .selectionOwner owner
  | .grabPointer | .grabKeyboard =>
    check (d ≤ 4) "invalid grab status"
    skip 24
    return if kind == .grabPointer then .pointerGrab d else .keyboardGrab d
  | .queryPointer =>
    check (d ≤ 1) "invalid same-screen flag"
    let result := ReplyData.pointer (d == 1) (← Reader.u32le) (← Reader.u32le)
      (← Reader.i16le) (← Reader.i16le) (← Reader.i16le) (← Reader.i16le) (← Reader.u16le)
    skip 6
    return result
  | .translateCoordinates =>
    check (d ≤ 1) "invalid same-screen flag"
    let result := ReplyData.translated (d == 1) (← Reader.u32le) (← Reader.i16le) (← Reader.i16le)
    skip 16
    return result
  | .getInputFocus =>
    check (d ≤ 2) "invalid focus revert mode"
    let focus ← Reader.u32le
    skip 20
    return .inputFocus d focus
  | .queryKeymap => return .keymap (← bytes 32)
  | .getKeyboardMapping count =>
    check (count != 0 && d != 0) "empty keyboard mapping"
    skip 24
    return .keyboardMapping d (← words (count.toNat * d.toNat))
  | .getModifierMapping =>
    skip 24
    return .modifierMapping d (← bytes (8 * d.toNat))
  | .getImage =>
    let visual ← Reader.u32le
    skip 20
    let r ← get
    return .image d visual (← bytes r.remaining)
  | .queryBestSize =>
    let result := ReplyData.bestSize (← Reader.u16le) (← Reader.u16le)
    skip 20
    return result
  | .queryExtension =>
    let result := ReplyData.extension (← flag) (← Reader.u8) (← Reader.u8) (← Reader.u8)
    skip 20
    return result
  | .bigRequestsEnable =>
    let maxWords ← Reader.u32le
    check (maxWords != 0) "empty BIG-REQUESTS limit"
    skip 20
    return .bigRequests maxWords

/-- Decode exactly one typed reply, requiring that the body fills the announced
frame. A count mismatch cannot borrow bytes from the next response. -/
def read (lim : Limits) (kind : ReplyKind) : Decoder Reply := fun r =>
  match Packet.read lim r with
  | .error e => .error e
  | .ok (p,s) =>
    if p.kind != .reply then .error (.malformed r.source r.pos "expected X11 reply")
    else match body lim kind p.detail p.window with
    | .error e => .error e
    | .ok (data,tail) =>
      let reply := Reply.mk p.sequence data
      if tail.atEnd && reply.size == p.size then .ok (reply,s)
      else .error (.malformed r.source tail.pos "inconsistent reply size")

/-- A decoded reply has the size of its packet, which is within the limit. -/
theorem read_size {lim : Limits} {kind : ReplyKind} {r next : Reader} {x : Reply}
    (ok : read lim kind r = .ok (x,next)) : x.size ≤ lim.displayReply := by
  unfold read at ok
  split at ok <;> try contradiction
  rename_i framed
  obtain ⟨_,_,_,_,_,_,hi,_⟩ := Packet.inspect_ok (Packet.read_ok framed)
  repeat' split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i checks
  cases ok
  rw [beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp checks).2]
  exact hi

/-- A successful extension query always carries the presence bit and codes. -/
theorem read_extension {lim : Limits} {r next : Reader} {x : Reply}
    (ok : read lim .queryExtension r = .ok (x,next)) :
    ∃ present major first err, x.data = .extension present major first err := by
  unfold read at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i parsed
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  simp only [body,bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure] at parsed
  repeat' split at parsed <;> try contradiction
  cases parsed
  exact ⟨_,_,_,_,rfl⟩

/-- For a framed RandR reply the production decoder uses only the packet
window. It returns the same sequence and next cursor, checks the body end
and compares the reconstructed footprint to the envelope. -/
theorem read_randr_iff {lim : Limits} {r s : Reader} {p : Packet}
    (framed : Packet.read lim r = .ok (p,s)) (kind : p.kind = .reply)
    (expected : RandR.Expected) (x : Reply) (t : Reader) :
    read lim (.randr expected) r = .ok (x,t) ↔
      ∃ a data tail, p.window.skip 8 = .ok ((),a) ∧
        RandR.replyBody lim expected a = .ok (data,tail) ∧
        tail.atEnd = true ∧ x = ⟨p.sequence,.randr data⟩ ∧ x.size = p.size ∧ s = t := by
  simp only [read,framed,kind,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,body,skip,
    bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure]
  cases head : p.window.skip 8 with
  | error e => simp
  | ok v =>
    obtain ⟨⟨⟩,a⟩ := v
    cases answer : RandR.replyBody lim expected a with
    | error e => simp [answer]
    | ok w =>
      obtain ⟨data,tail⟩ := w
      simp [answer]
      split <;> grind

/-- In particular, a version request cannot receive a monitor payload. -/
theorem read_randr_version {lim : Limits} {r next : Reader} {x : Reply}
    (ok : read lim (.randr .version) r = .ok (x,next)) :
    ∃ v, x.data = .randr (.version v) := by
  cases frame : Packet.read lim r with
  | error e => simp [read,frame] at ok
  | ok pair =>
    obtain ⟨p,t⟩ := pair
    by_cases kind : p.kind = .reply
    · obtain ⟨_,data,_,_,bodyOk,_,rfl,_⟩ := (read_randr_iff frame kind .version x next).mp ok
      have fields := (RandR.replyBody_fields bodyOk).1
      cases data
      · exact ⟨_,rfl⟩
      · exact False.elim fields
    · simp [read,frame,kind] at ok

/-- A reply to `XkbGetMap` is accepted whatever it holds, once its frame is complete. It gives the map
of `XkbMap.replyBody`, or only its own size if that decoder refuses it. -/
theorem read_keySymbols {lim : Limits} {first last : UInt8} {r s : Reader} {p : Packet}
    (framed : Packet.read lim r = .ok (p,s)) (kind : p.kind = .reply) :
    ∃ map, read lim (.keySymbols first last) r = .ok (⟨p.sequence,.keySymbols map⟩,s) ∧
      ∃ w, p.window.skip 8 = .ok ((),w) ∧ match map with
        | .ok m => ∃ t, XkbMap.replyBody lim first last w = .ok (m,t)
        | .error n => n = p.size ∧ ∃ e, XkbMap.replyBody lim first last w = .error e := by
  have len := (Packet.inspect_ok (Packet.read_ok framed)).2.2.2.2.1
  have low := (Packet.inspect_ok (Packet.read_ok framed)).2.2.2.2.2.1
  obtain ⟨⟨⟩,w,skipped⟩ : ∃ u w, p.window.skip 8 = .ok (u,w) := by
    have ok := (Reader.skip_isOk_iff p.window 8).mpr (by omega)
    cases h : p.window.skip 8 with
    | error e => rw [h] at ok; cases ok
    | ok x => exact ⟨_,_,rfl⟩
  have left := (Reader.skip_step skipped).remaining
  have kept : p.window.skip 8 = .ok ((),w) := skipped
  cases answer : XkbMap.replyBody lim first last w with
  | ok x =>
    obtain ⟨m,t⟩ := x
    obtain ⟨step,done,-,-⟩ := XkbMap.replyBody_ok answer
    have rest := step.remaining
    have none : t.remaining = 0 := by simp only [Reader.remaining]; omega
    have size : 40 + m.wireSize = p.size := by omega
    have parsed : body lim (.keySymbols first last) p.detail p.window =
        .ok (.keySymbols (.ok m),t) := by
      simp only [body,skip,symbols,bind,StateT.bind,Except.bind,kept,answer,pure,StateT.pure,
        Except.pure]
    refine ⟨.ok m,?_,w,kept,t,answer⟩
    simp [read,framed,kind,parsed,Reply.size,size,Reader.atEnd,done]
  | error e =>
    obtain ⟨⟨⟩,t,all⟩ : ∃ u t, w.skip w.remaining = .ok (u,t) := by
      have ok := (Reader.skip_isOk_iff w w.remaining).mpr (Nat.le_refl _)
      cases h : w.skip w.remaining with
      | error e => rw [h] at ok; cases ok
      | ok x => exact ⟨_,_,rfl⟩
    have rest := (Reader.skip_step all).remaining
    have done : t.pos = t.stop := by
      have := t.pos_le_stop
      simp only [Reader.remaining] at rest ⊢
      omega
    have size : 8 + w.remaining = p.size := by omega
    have parsed : body lim (.keySymbols first last) p.detail p.window =
        .ok (.keySymbols (.error p.size),t) := by
      simp only [body,skip,symbols,bind,StateT.bind,Except.bind,kept,answer,all,Except.map,size,
        pure,StateT.pure,Except.pure]
    refine ⟨.error p.size,?_,w,kept,rfl,e,answer⟩
    simp [read,framed,kind,parsed,Reply.size,Reader.atEnd,done]

/-- Decode a buffer containing just one complete reply. -/
def decode (lim : Limits) (kind : ReplyKind) (input : ByteArray) : Result Reply :=
  Packet.exactBuffer (read lim kind) input

/-- Inversion at the actual dispatch table. No core reply, including the
settings property decoder, can be mistaken for an extension payload. -/
theorem randr_source {lim : Limits} {r next : Reader} {kind seq data}
    (ok : read lim kind r = .ok (⟨seq,.randr data⟩,next)) :
    ∃ k, kind = .randr k := by
  unfold read at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i parsed
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  cases kind
  case randr => exact ⟨_,rfl⟩
  all_goals
    simp only [body,property,bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure] at parsed
    repeat' split at parsed <;> try contradiction
    all_goals first
      | cases parsed
      | (simp only [bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure] at parsed
         split at parsed <;> try contradiction
         repeat' split at parsed <;> try contradiction
         all_goals cases parsed)

/-! ### Production RandR work, including the reconstructed size check -/

private def countSize (data : RandR.Response) : Nat × Nat :=
  match data with
  | .version _ => (32,0)
  | .monitors snap =>
    snap.monitors.foldl (fun (n,w) m => (n + 24 + 4*m.outputs.size,w+4)) (32,0)

private theorem countFold (ms : List RandR.Monitor) (n w : Nat) :
    ms.foldl (fun (n,w) m => (n + 24 + 4*m.outputs.size,w+4)) (n,w) =
      (ms.foldl (fun a m => a + 24 + 4*m.outputs.size) n,w+4*ms.length) := by
  induction ms generalizing n w with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons,List.length_cons,ih]
    congr 1
    omega

private theorem countSize_eq (seq : UInt16) (data : RandR.Response) :
    countSize data = ((Reply.mk seq (.randr data)).size,4*RandR.Work.visits data) := by
  cases data with
  | version _ => rfl
  | monitors snap =>
    simpa only [countSize,size,RandR.Work.visits,Array.foldl_toList,Array.length_toList,
      Nat.zero_add] using countFold snap.monitors.toList 32 0

private theorem body_counted (lim : Limits) (kind : RandR.Expected) (d : UInt8) (r : Reader) :
    body lim (.randr kind) d r =
      (RandR.Work.framed lim kind r).1.map (fun (data,t) => (.randr data,t)) := by
  rw [(RandR.Work.framed_spec lim kind r).1]
  simp only [body,skip,bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure]
  cases r.skip 8 with
  | error _ => rfl
  | ok pair =>
    obtain ⟨_,t⟩ := pair
    simp only
    cases RandR.replyBody lim kind t <;> rfl

/-- Count the actual production reply path selected by a pending RandR
request. Forty units cover the fixed eight-byte peek, constant-time reader
slice, tag and envelope checks and final dispatch. Charge four operations
per monitor in the size fold even if the cursor check could short-circuit. -/
def randrReadW (lim : Limits) (kind : RandR.Expected) (r : Reader) :
    Result (Reply × Reader) × Nat :=
  match Packet.read lim r with
  | .error e => (.error e,40)
  | .ok (p,s) =>
    if p.kind != .reply then (.error (.malformed r.source r.pos "expected X11 reply"),40)
    else
      let parsed := RandR.Work.framed lim kind p.window
      match parsed.1 with
      | .error e => (.error e,40 + parsed.2)
      | .ok (data,tail) =>
        let counted := countSize data
        let result := if tail.atEnd && counted.1 == p.size then
            .ok (Reply.mk p.sequence (.randr data),s)
          else .error (.malformed r.source tail.pos "inconsistent reply size")
        (result,40 + parsed.2 + counted.2)

/-- The complete result includes any refusal reason and its byte offset.
All three traversals are bounded on success and on failure. -/
theorem randrReadW_spec (lim : Limits) (kind : RandR.Expected) (r : Reader) :
    (randrReadW lim kind r).1 = read lim (.randr kind) r ∧
    (randrReadW lim kind r).2 ≤ 60 + lim.children * RandR.Work.fee lim.children + 4*lim.children := by
  simp only [randrReadW,read]
  split
  · exact ⟨rfl,by omega⟩
  rename_i p s _
  split
  · exact ⟨rfl,by omega⟩
  obtain ⟨_,cost,cap⟩ := RandR.Work.framed_spec lim kind p.window
  rw [body_counted]
  cases h : (RandR.Work.framed lim kind p.window).1 with
  | error e => exact ⟨rfl,by dsimp; omega⟩
  | ok pair =>
    obtain ⟨data,tail⟩ := pair
    have fits := cap data tail h
    simp only [countSize_eq p.sequence data,Except.map]
    exact ⟨True.intro,by omega⟩

end Reply
end LeanGtk.X11.Wire
