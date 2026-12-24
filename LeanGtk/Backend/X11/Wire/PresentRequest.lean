import LeanGtk.Backend.X11.Wire.PresentReply
import LeanGtk.Backend.X11.Wire.GraphicsRequest

/-! # Present extension requests and version reply (Plan.md §4.10 B-1, B-2)

X.Org xorgproto present_proto.h and presentproto.txt. Three requests are modelled:
QueryVersion, SelectInput and NotifyMSC. `PresentPixmap` is left out. A frame clock needs
only the time of the next refresh, and the pixels already travel by MIT-SHM or PutImage.

A 64-bit field is one integer in the client's byte order, so its low word comes first.
-/

namespace LeanGtk.X11.PresentExt
open Bytes Wire

/-- Use the normal core reply decoder for the initial extension query. -/
def query : GraphicsRequest := .queryExtension "Present".toUTF8

/-- The connection's code. The extension has no errors of its own, and its events are
generic ones, so the other two codes of QueryExtension say nothing. -/
structure Extension where
  opcode : UInt8
  deriving DecidableEq, Repr

/-- Extension codes lie outside the core range. -/
def Extension.valid (e : Extension) : Bool := e.opcode ≥ 128

/-- Absence of the extension is normal and selects the timer. -/
def discover : ReplyData → Result (Option Extension)
  | .extension false .. => .ok none
  | .extension true op _ _ =>
    if (Extension.mk op).valid then .ok (some ⟨op⟩)
    else .error (.protocol "Present" "invalid extension code")
  | _ => .error (.protocol "Present" "expected QueryExtension reply")

/-- Low word of a 64-bit field. -/
def low (x : UInt64) : UInt32 := x.toUInt32

/-- High word of a 64-bit field. -/
def high (x : UInt64) : UInt32 := (x >>> 32).toUInt32

/-- Put the two words of a 64-bit field together. -/
def join (lo hi : UInt32) : UInt64 := (hi.toUInt64 <<< 32) + lo.toUInt64

/-- No 64-bit value is changed on the way. -/
theorem join_split (x : UInt64) : join (low x) (high x) = x := by
  apply UInt64.toNat_inj.mp
  have := x.toNat_lt
  simp only [join,low,high,UInt64.toNat_add,UInt64.toNat_shiftLeft,UInt32.toNat_toUInt64,
    UInt64.toNat_toUInt32,UInt64.toNat_shiftRight,UInt64.reduceToNat,Nat.reduceMod,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  omega

/-- Encode one CARD64. -/
def w64 (x : UInt64) : ByteArray := Fields.w32 (low x) ++ Fields.w32 (high x)

/-- Read a CARD64 and keep the following bytes. -/
def r64 (b : ByteArray) : Option (UInt64 × ByteArray) := do
  let (lo,b) ← Fields.r32 b
  let (hi,b) ← Fields.r32 b
  return (join lo hi,b)

/-- A CARD64 followed by arbitrary fields is decoded exactly. -/
theorem read64 (x : UInt64) (b : ByteArray) : r64 (w64 x ++ b) = some (x,b) := by
  simp only [r64,w64,ByteArray.append_assoc,Fields.read32,bind,Option.bind,pure,join_split]

/-- One question for a refresh of the window's screen. The answer comes at `target` if that
is still ahead. Otherwise it comes at once if `divisor` is zero, and at the next refresh with
`msc % divisor = remainder` if not. -/
structure Notify where
  window : UInt32
  serial : UInt32
  target : UInt64 := 0
  divisor : UInt64 := 1
  remainder : UInt64 := 0
  deriving DecidableEq, Repr

/-- The server refuses a remainder that the divisor can never leave. -/
def Notify.valid (n : Notify) : Bool :=
  n.window != 0 && (if n.divisor == 0 then n.remainder == 0 else n.remainder < n.divisor)

/-- The requests in use. Only QueryVersion has a reply. -/
inductive Operation where
  | queryVersion
  /-- Send completion events for a window to the event context `context`, or end that. The
  context is an identifier from the client's own range. -/
  | select (context window : UInt32) (enable : Bool)
  | notify (n : Notify)
  deriving DecidableEq, Repr

namespace Operation
open Fields

/-- Protocol minor opcode, also used for error correlation. -/
def minor : Operation → UInt8
  | .queryVersion => 0
  | .notify _ => 2
  | .select .. => 3

/-- Reject null identifiers and impossible remainders. -/
def valid : Operation → Bool
  | .queryVersion => true
  | .select context window _ => context != 0 && window != 0
  | .notify n => n.valid

/-- Fields in protocol order. We speak version 1.0. The event mask has the bit of
CompleteNotify only. -/
def fields (major : UInt8) (op : Operation) : Fields :=
  ⟨major,op.minor,match op with
    | .queryVersion => w32 1 ++ w32 0
    | .select context window enable => w32 context ++ w32 window ++ w32 (if enable then 2 else 0)
    | .notify n => w32 n.window ++ w32 n.serial ++ w32 0 ++ w64 n.target ++ w64 n.divisor ++
        w64 n.remainder,.empty⟩

/-- Emit exactly one request with the negotiated major opcode. -/
def encode (lim : Limits) (caps : Request.Caps) (e : Extension) (op : Operation) :
    Result ByteArray :=
  if e.valid && op.valid then (op.fields e.opcode).encode lim caps
  else .error (.invalidArgument "invalid Present request")

private def parse (r : Request) : Option Operation := do
  let b := r.body
  match r.detail with
  | 0 => return .queryVersion
  | 2 =>
    let (window,b) ← r32 b
    let (serial,b) ← r32 b
    let (_,b) ← r32 b
    let (target,b) ← r64 b
    let (divisor,b) ← r64 b
    let (remainder,_) ← r64 b
    return .notify {window,serial,target,divisor,remainder}
  | 3 =>
    let (context,b) ← r32 b
    let (window,b) ← r32 b
    let (mask,_) ← r32 b
    return .select context window (mask != 0)
  | _ => none

/-- Model of the server's decoder. Reject constant or unused fields that differ from ours. -/
def decode (lim : Limits) (caps : Request.Caps) (e : Extension) (b : ByteArray) :
    Result Operation := do
  let r ← decodeRequest lim caps b
  let some op := parse r | throw (.malformed "X11 request" 0 "invalid Present request")
  if op.valid && decide ((op.fields e.opcode).packet = r) then return op
  else throw (.malformed "X11 request" 0 "invalid Present request")

private theorem parse_fields (major : UInt8) (op : Operation) :
    parse (op.fields major).packet = some op := by
  have pad : Request.pad .empty = .empty := by rfl
  cases op with
  | queryVersion => rfl
  | select context window enable =>
    simp only [parse,fields,Fields.packet,minor,pad,ByteArray.append_assoc]
    simp only [read32,bind,Option.bind,pure]
    cases enable <;> rfl
  | notify n =>
    simp only [parse,fields,Fields.packet,minor,pad,ByteArray.append_assoc]
    simp only [read32,read64,bind,Option.bind,pure]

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
      .error (.malformed r.source r.pos "unexpected Present reply")
    else match (do (fun w : Reader => w.skip 8 : Decoder Unit); replyBody) p.window with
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

end LeanGtk.X11.PresentExt
