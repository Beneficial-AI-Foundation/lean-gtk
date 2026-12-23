import LeanGtk.Backend.X11.Wire.ShmReply
import LeanGtk.Backend.X11.Wire.GraphicsRequest
import LeanGtk.Backend.X11.Wire.Error
import LeanGtk.Backend.X11.Wire.Event

/-! # MIT-SHM requests, version reply and completion event (Plan.md §4.10 B-1, B-2, B-6)

X.Org xorgproto shmproto.h and shm.h. Four requests are modelled. The memory travels as a
descriptor (`ShmAttachFd`, version 1.2), never as a System V identifier: an identifier is a
small number that names some other segment when client and server have different IPC
namespaces. The descriptor itself is ancillary data on the socket, not part of the packet.

Images are 32-bit ZPixmaps, and every put asks for its completion event.
-/

namespace LeanGtk.X11.Shm
open Bytes Wire

/-- Use the normal core reply decoder for the initial extension query. -/
def query : GraphicsRequest := .queryExtension "MIT-SHM".toUTF8

/-- Connection-local codes from QueryExtension. There is one event and one error. -/
structure Extension where
  opcode : UInt8
  firstEvent : UInt8
  firstError : UInt8
  deriving DecidableEq, Repr

/-- Extension codes lie outside the core ranges, the event below the synthetic bit. -/
def Extension.valid (e : Extension) : Bool :=
  e.opcode ≥ 128 && e.firstEvent ≥ 64 && e.firstEvent ≤ 127 && e.firstError ≥ 128

/-- Absence of the extension is normal and selects PutImage. -/
def discover : ReplyData → Result (Option Extension)
  | .extension false .. => .ok none
  | .extension true op event error =>
    let e : Extension := ⟨op,event,error⟩
    if e.valid then .ok (some e) else .error (.protocol "MIT-SHM" "invalid extension codes")
  | _ => .error (.protocol "MIT-SHM" "expected QueryExtension reply")

/-- One copy from a segment to a drawable. The segment holds an image of `totalWidth` by
`totalHeight` pixels from byte `offset`. The source rectangle selects a part of it. -/
structure Put where
  drawable : UInt32
  gc : UInt32
  totalWidth : UInt16
  totalHeight : UInt16
  srcX : UInt16 := 0
  srcY : UInt16 := 0
  width : UInt16
  height : UInt16
  x : Int16
  y : Int16
  depth : UInt8
  segment : UInt32
  offset : UInt32 := 0
  deriving DecidableEq, Repr

/-- The server checks the same conditions, and answers a violation with an error. -/
def Put.valid (p : Put) : Bool :=
  (p.depth == 24 || p.depth == 32) && p.segment != 0 && p.offset.toNat % 4 == 0 &&
    p.width != 0 && p.height != 0 &&
    p.srcX.toNat + p.width.toNat ≤ p.totalWidth.toNat &&
    p.srcY.toNat + p.height.toNat ≤ p.totalHeight.toNat

/-- The requests in use. Only QueryVersion has a reply. -/
inductive Operation where
  | queryVersion
  /-- Give the server read-only access to the descriptor sent with this packet. -/
  | attachFd (segment : UInt32)
  | detach (segment : UInt32)
  | putImage (put : Put)
  deriving DecidableEq, Repr

namespace Operation
open Fields

/-- Protocol minor opcode, also used for error correlation. -/
def minor : Operation → UInt8
  | .queryVersion => 0
  | .attachFd _ => 6
  | .detach _ => 2
  | .putImage _ => 3

/-- Reject the null identifier and rectangles outside the segment's image. -/
def valid : Operation → Bool
  | .queryVersion => true
  | .attachFd s | .detach s => s != 0
  | .putImage p => p.valid

/-- Fields in protocol order. ZPixmap is format 2. Access is always read-only. -/
def fields (major : UInt8) (op : Operation) : Fields :=
  ⟨major,op.minor,match op with
    | .queryVersion => .empty
    | .attachFd s => w32 s ++ w8 1 ++ w8 0 ++ w16 0
    | .detach s => w32 s
    | .putImage p => w32 p.drawable ++ w32 p.gc ++ w16 p.totalWidth ++ w16 p.totalHeight ++
        w16 p.srcX ++ w16 p.srcY ++ w16 p.width ++ w16 p.height ++ wS p.x ++ wS p.y ++
        w8 p.depth ++ w8 2 ++ w8 1 ++ w8 0 ++ w32 p.segment ++ w32 p.offset,.empty⟩

/-- Emit exactly one request with the negotiated major opcode. -/
def encode (lim : Limits) (caps : Request.Caps) (e : Extension) (op : Operation) :
    Result ByteArray :=
  if e.valid && op.valid then (op.fields e.opcode).encode lim caps
  else .error (.invalidArgument "invalid MIT-SHM request")

private def parse (r : Request) : Option Operation := do
  let b := r.body
  match r.detail with
  | 0 => return .queryVersion
  | 6 =>
    let (s,_) ← r32 b
    return .attachFd s
  | 2 =>
    let (s,_) ← r32 b
    return .detach s
  | 3 =>
    let (drawable,b) ← r32 b
    let (gc,b) ← r32 b
    let (totalWidth,b) ← r16 b
    let (totalHeight,b) ← r16 b
    let (srcX,b) ← r16 b
    let (srcY,b) ← r16 b
    let (width,b) ← r16 b
    let (height,b) ← r16 b
    let (x,b) ← rS b
    let (y,b) ← rS b
    let (depth,b) ← r8 b
    let (_,b) ← r8 b
    let (_,b) ← r8 b
    let (_,b) ← r8 b
    let (segment,b) ← r32 b
    let (offset,_) ← r32 b
    return .putImage {drawable,gc,totalWidth,totalHeight,srcX,srcY,width,height,x,y,depth,segment,offset}
  | _ => none

/-- Model of the server's decoder. Reject constant or unused fields that differ from ours. -/
def decode (lim : Limits) (caps : Request.Caps) (e : Extension) (b : ByteArray) :
    Result Operation := do
  let r ← decodeRequest lim caps b
  let some op := parse r | throw (.malformed "X11 request" 0 "invalid MIT-SHM request")
  if op.valid && decide ((op.fields e.opcode).packet = r) then return op
  else throw (.malformed "X11 request" 0 "invalid MIT-SHM request")

private theorem parse_fields (major : UInt8) (op : Operation) :
    parse (op.fields major).packet = some op := by
  have pad : Request.pad .empty = .empty := by rfl
  cases op with
  | queryVersion => rfl
  | attachFd s =>
    simp only [parse,fields,Fields.packet,minor,pad,ByteArray.append_assoc]
    simp only [read32,bind,Option.bind,pure]
  | detach s =>
    have h := read32 s .empty
    rw [ByteArray.append_empty] at h
    simp only [parse,fields,Fields.packet,minor,pad,ByteArray.append_empty,h,bind,Option.bind,pure]
  | putImage p =>
    simp only [parse,fields,Fields.packet,minor,pad,ByteArray.append_assoc]
    simp only [read8,read16,read32,readS,bind,Option.bind,pure]

/-- Accepted requests have the exact frame, opcode, minor opcode and size. -/
theorem wire {lim : Limits} {caps : Request.Caps} {e : Extension} {op : Operation}
    {b : ByteArray} (h : op.encode lim caps e = .ok b) :
    e.valid ∧ op.valid ∧ (op.fields e.opcode).WireLaw lim caps b := by
  unfold encode at h
  split at h
  · rename_i ok
    rw [Bool.and_eq_true] at ok
    exact ⟨ok.1,ok.2,Fields.wire _ _ _ _ h⟩
  · contradiction

/-- The model decoder recovers every accepted request from its bytes. -/
theorem decode_encode {lim : Limits} {caps : Request.Caps} {e : Extension} {op : Operation}
    {b : ByteArray} (h : op.encode lim caps e = .ok b) : decode lim caps e b = .ok op := by
  have valid := (wire h).2.1
  unfold encode at h
  split at h
  · rw [Fields.encode_eq] at h
    simp only [decode,decodeRequest_encode _ _ _ _ h,bind,Except.bind,parse_fields,valid,
      decide_true,Bool.and_self,↓reduceIte,pure,Except.pure]
  · contradiction

end Operation

/-- Read the reply to our QueryVersion with the given sequence number, and nothing after it. -/
def readVersion (lim : Limits) (sequence : UInt16) : Decoder Version := fun r =>
  match Packet.read lim r with
  | .error err => .error err
  | .ok (p,next) =>
    if p.kind != .reply || p.sequence != sequence || p.extraWords != 0 then
      .error (.malformed r.source r.pos "unexpected MIT-SHM reply")
    else match (do (fun w : Reader => w.skip 8 : Decoder Unit); replyBody p.detail) p.window with
      | .error err => .error err
      | .ok (v,_) => .ok (v,next)

/-- A version reply advances the input by exactly one 32-byte packet. -/
theorem readVersion_progress {lim : Limits} {sequence : UInt16} {r s : Reader} {v : Version}
    (ok : readVersion lim sequence r = .ok (v,s)) :
    r.Step 32 s ∧ s.remaining < r.remaining ∧ 32 ≤ lim.displayReply := by
  unfold readVersion at ok
  split at ok
  · contradiction
  rename_i p t h
  have valid := Packet.inspect_ok (Packet.read_ok h)
  split at ok
  · contradiction
  rename_i exact
  split at ok
  · contradiction
  cases ok
  have size : p.size = 32 := by
    simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,not_or,Decidable.not_not] at exact
    simp [Packet.size,exact.2]
  obtain ⟨step,_,_,_,_,_,fits,less⟩ := valid
  rw [size] at step fits
  exact ⟨step,less,fits⟩

/-- The server has finished reading the source of one put. -/
structure Completion where
  drawable : UInt32
  segment : UInt32
  offset : UInt32
  deriving DecidableEq, Repr

/-- Event body as the server writes it, after the code, detail and sequence bytes. -/
def Completion.body (e : Extension) (c : Completion) : ByteArray :=
  Fields.w32 c.drawable ++ (Fields.w16 3 ++ (Fields.w8 e.opcode ++ (Fields.w8 0 ++
    (Fields.w32 c.segment ++ (Fields.w32 c.offset ++ Request.zeros 12)))))

/-- Recognize only a real event of this extension that names our put request. The core
decoder has already removed the first four bytes and separated the synthetic bit. -/
def completion? (e : Extension) (event : ServerEvent) : Option Completion := do
  guard (e.valid && !event.sent && event.code == e.firstEvent)
  let .unknown _ data := event.data | none
  guard (data.size == 28)
  let (drawable,b) ← Fields.r32 data
  let (minor,b) ← Fields.r16 b
  let (major,b) ← Fields.r8 b
  let (_,b) ← Fields.r8 b
  let (segment,b) ← Fields.r32 b
  let (offset,_) ← Fields.r32 b
  guard (minor == 3 && major == e.opcode)
  return ⟨drawable,segment,offset⟩

/-- The decoder recovers every completion the server can write. -/
theorem completion_body (e : Extension) (c : Completion) (detail : UInt8)
    (sequence : Option UInt16) (ok : e.valid) :
    completion? e ⟨e.firstEvent,false,sequence,.unknown detail (c.body e)⟩ = some c := by
  have size : (c.body e).size = 28 := by
    simp only [Completion.body,ByteArray.size_append]
    rfl
  simp only [completion?,ok,size,Bool.not_false,Bool.and_self,beq_self_eq_true,guard,↓reduceIte,
    bind,Option.bind,pure]
  simp only [Completion.body,Fields.read32,Fields.read16,Fields.read8,beq_self_eq_true,
    Bool.and_self,↓reduceIte]

/-- Whatever a client can send with SendEvent carries the synthetic bit and is ignored. -/
theorem completion_real {e : Extension} {event : ServerEvent} {c : Completion}
    (h : completion? e event = some c) : event.sent = false ∧ event.code = e.firstEvent := by
  simp only [completion?,guard,bind,Option.bind] at h
  split at h
  · contradiction
  rename_i ok
  split at ok
  · rename_i cond
    simp only [Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,beq_iff_eq] at cond
    exact ⟨cond.1.2,cond.2⟩
  · contradiction

/-- The extension's only error: a segment identifier the server does not know. -/
def badSegment (e : Extension) (err : ServerError) : Bool :=
  err.code == .extension e.firstError && err.major == e.opcode

end LeanGtk.X11.Shm
