import LeanGtk.Backend.X11.Wire.Setup

/-!
# X11 request framing (Plan.md §3.4, §4.10 B-2)

The [core request header](https://www.x.org/releases/X11R7.7/doc/xproto/x11protocol.html)
counts four-byte units including the header. After
[BIG-REQUESTS](https://www.x.org/releases/current/doc/bigreqsproto/bigreq.html)
is enabled, a zero CARD16 introduces a CARD32 count including the extra word.
Only operation-specific fields identify trailing padding, so the generic wire
model keeps the complete aligned body.
-/

namespace LeanGtk.X11.Wire

open Bytes

/-- Major opcode, operation-specific second byte and body including any padding. -/
structure Request where
  opcode : UInt8
  detail : UInt8
  body : ByteArray
  deriving DecidableEq

namespace Request

/-- Negotiated maximum lengths, in four-byte units. Supply big only after Enable succeeds. -/
structure Caps where
  standard : UInt16
  big : Option UInt32 := none
  deriving DecidableEq, Repr

/-- Setup alone authorizes only ordinary requests. -/
def Caps.ofSetup (s : Setup.Info) : Caps := ⟨s.maxRequestLength,none⟩

/-- Maximum extended count. Zero also represents an unavailable extension. -/
def Caps.extended (c : Caps) : Nat := (c.big.getD 0).toNat

/-- Form of the actual encoded field. -/
inductive Length where
  | standard (count : UInt16)
  | big (count : UInt32)
  deriving DecidableEq, Repr

/-- Total number of four-byte units, including the header. -/
def Length.units : Length → Nat
  | .standard n => n.toNat
  | .big n => n.toNat

/-- Number of bytes before the request body. -/
def Length.headerSize : Length → Nat
  | .standard _ => 4
  | .big _ => 8

/-- A legal count encodes at least the header and stays within the negotiated maximum. -/
def Length.Fits (c : Caps) : Length → Prop
  | .standard n => 1 ≤ n.toNat ∧ n.toNat ≤ c.standard.toNat
  | .big n => 2 ≤ n.toNat ∧ n.toNat ≤ c.extended

instance (c : Caps) (l : Length) : Decidable (l.Fits c) := by
  cases l <;> simp only [Length.Fits] <;> infer_instance

/-- Four-byte alignment for opaque fields. All newly introduced bytes are zero. -/
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- Complete a variable-length final field. Already aligned fields are unchanged. -/
def pad (data : ByteArray) : ByteArray :=
  if pad4 data.size = 0 then data else data ++ zeros (pad4 data.size)

/-- The canonical representation of a request before the framing header. -/
def padded (opcode detail : UInt8) (payload : ByteArray) : Request :=
  ⟨opcode,detail,pad payload⟩

/-- Exact zero suffix and size, including the aligned case. -/
theorem pad_eq (data : ByteArray) : pad data = data ++ zeros (pad4 data.size) := by
  unfold pad
  split
  · rename_i h
    rw [h]
    exact ByteArray.append_empty.symm
  · rfl

/-- Padding adds fewer than four bytes and makes a complete number of words. -/
theorem pad_size (data : ByteArray) :
    (pad data).size = data.size + pad4 data.size ∧ pad4 data.size < 4 ∧
    (pad data).size % 4 = 0 := by
  have hs : (zeros (pad4 data.size)).size = pad4 data.size := by
    exact Array.size_replicate ..
  rw [pad_eq,ByteArray.size_append,hs]
  exact ⟨rfl,Reader.padTo_spec data.size 4 (by decide)⟩

/-- Check the logical body length in Nat before narrowing any count or copying
payloads. Prefer the short form whenever it fits the setup limit. -/
def plan (lim : Limits) (caps : Caps) (opcode : UInt8) (bodyBytes : Nat) : Result Length :=
  let units := bodyBytes / 4 + 1
  if opcode = 0 then .error (.invalidArgument "X11 request opcode zero")
  else if bodyBytes % 4 ≠ 0 then .error (.invalidArgument "unaligned X11 request body")
  else if units ≤ caps.standard.toNat then
    if bodyBytes + 4 ≤ lim.displayReply then .ok (.standard units.toUInt16)
    else .error (.limitExceeded .displayReply (bodyBytes+4) lim.displayReply)
  else if units + 1 ≤ caps.extended then
    if bodyBytes + 8 ≤ lim.displayReply then .ok (.big (units+1).toUInt32)
    else .error (.limitExceeded .displayReply (bodyBytes+8) lim.displayReply)
  else .error (.invalidArgument "X11 request exceeds negotiated maximum")

/-- A successful plan counts exactly the encoded bytes. Extended counts
include the additional length word and require a negotiated extension. -/
theorem plan_ok (lim : Limits) (caps : Caps) (op : UInt8) (n : Nat) (l : Length)
    (h : plan lim caps op n = .ok l) :
    op ≠ 0 ∧ l.Fits caps ∧ l.headerSize + n = 4*l.units ∧
    4*l.units ≤ lim.displayReply := by
  have hs := caps.standard.toNat_lt
  have hb : caps.extended < 4294967296 := (caps.big.getD 0).toNat_lt
  unfold plan at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  · split at h <;> try contradiction
    cases h
    refine ⟨by assumption,?_⟩
    simp [Length.Fits,Length.headerSize,Length.units]
    omega
  · split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    refine ⟨by assumption,?_⟩
    simp [Length.Fits,Length.headerSize,Length.units]
    omega

/-- Write the selected length in the client's negotiated little-endian order. -/
def header (op detail : UInt8) (l : Length) : Writer :=
  let w := ((Writer.empty 8).u8 op).u8 detail
  match l with
  | .standard n => w.u16le n
  | .big n => (w.u16le 0).u32le n

/-- Encoded headers have the advertised width. -/
theorem header_size (op detail : UInt8) (l : Length) :
    (header op detail l).bytes.size = l.headerSize := by
  change (header op detail l).size = _
  cases l <;> simp only [header,Writer.size_u32le,Writer.size_u16le,Writer.size_u8] <;> rfl

/-- Encode a body already aligned by the operation schema. -/
def encode (lim : Limits) (caps : Caps) (r : Request) : Result ByteArray := do
  let l ← plan lim caps r.opcode r.body.size
  return (header r.opcode r.detail l).bytes ++ r.body

/-- Encode arbitrary payload bytes with zero padding after all budget checks. -/
def encodePayload (lim : Limits) (caps : Caps) (opcode detail : UInt8) (payload : ByteArray) :
    Result ByteArray := do
  let l ← plan lim caps opcode (payload.size + pad4 payload.size)
  return (header opcode detail l).bytes ++ pad payload

/-- Supplying an unpadded final field is equivalent to framing the canonical body. -/
theorem encodePayload_eq (lim : Limits) (caps : Caps) (opcode detail : UInt8) (payload : ByteArray) :
    encodePayload lim caps opcode detail payload =
      encode lim caps (padded opcode detail payload) := by
  simp only [encodePayload,encode,padded,(pad_size payload).1]

/-- Expose the checked count, exact serialized header and unchanged aligned body. -/
theorem encoded (lim : Limits) (caps : Caps) (r : Request) (b : ByteArray)
    (h : encode lim caps r = .ok b) :
    ∃ l, plan lim caps r.opcode r.body.size = .ok l ∧
      b = (header r.opcode r.detail l).bytes ++ r.body ∧ b.size = 4*l.units := by
  simp only [encode,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i l hl
  cases h
  exact ⟨l,hl,rfl,by rw [ByteArray.size_append,header_size,(plan_ok _ _ _ _ _ hl).2.2.1]⟩

/-- Each padding position, including the last byte on the wire, contains zero. -/
theorem padding_byte (pre data : ByteArray) (j : Nat) (hj : j < pad4 data.size) :
    (pre ++ pad data)[pre.size + data.size + j]? = some 0 := by
  have hz : (zeros (pad4 data.size)).size = pad4 data.size := Array.size_replicate ..
  rw [pad_eq,← ByteArray.append_assoc]
  have hi : pre.size + data.size + j <
      (pre ++ data ++ zeros (pad4 data.size)).size := by
    rw [ByteArray.size_append,ByteArray.size_append,hz]; omega
  simp only [getElem?_def,hi,↓reduceDIte]
  rw [ByteArray.getElem_append_right (by rw [ByteArray.size_append]; omega)]
  simp [zeros,ByteArray.getElem_eq_getElem_data]

/-- The request's major and detail bytes remain at offsets zero and one in both forms. -/
theorem opcode_bytes (op detail : UInt8) (l : Length) (data : ByteArray) :
    ((header op detail l).bytes ++ data)[0]? = some op ∧
    ((header op detail l).bytes ++ data)[1]? = some detail := by
  have h : 2 ≤ (header op detail l).bytes.size := by
    rw [header_size]; cases l <;> simp [Length.headerSize]
  have hw : (header op detail l).bytes[0]? = some op ∧
      (header op detail l).bytes[1]? = some detail := by
    cases l <;> simp [header,Writer.u16le,Writer.u32le,Writer.getElem?_u8,
      Writer.size_u8,show (Writer.empty 8).size = 0 from rfl]
  have h0 : 0 < (header op detail l).bytes.size := by omega
  have h1 : 1 < (header op detail l).bytes.size := h
  have h2 : 0 < (header op detail l).bytes.size + data.size := by omega
  have h3 : 1 < (header op detail l).bytes.size + data.size := by omega
  simpa [getElem?_def,h0,h1,h2,h3] using hw

end Request
end LeanGtk.X11.Wire
