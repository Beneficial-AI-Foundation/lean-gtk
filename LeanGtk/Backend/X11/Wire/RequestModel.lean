import LeanGtk.Backend.X11.Wire.Request

/-!
# Model decoder for one X11 request (Plan.md §3.4, §4.10 B-2)

Read the actual count fields from a bounded byte string. A zero short length
requires a second word. Reject partial packets, trailing bytes, an unnegotiated
extension or an out-of-range length before extracting the body. The framing
decoder needs no side information from the encoder. A typed operation can
then validate its own zero padding using its decoded field counts.
-/

namespace LeanGtk.X11.Wire

open Bytes

namespace Request

/-- Decoded wire header, preserving the short or extended count. -/
structure Header where
  opcode : UInt8
  detail : UInt8
  length : Length
  deriving DecidableEq, Repr

private def atOffset {α : Type} (read : Reader → Result (α × Reader)) (b : ByteArray)
    (i : Nat) : Result α :=
  (read (.ofBytesAt b i "X11 request")).map Prod.fst

/-- Parse only the header without allocating a body. Header reads are at most eight bytes. -/
def readHeader (b : ByteArray) : Result Header := do
  let op ← atOffset Reader.u8 b 0
  let detail ← atOffset Reader.u8 b 1
  let n ← atOffset Reader.u16le b 2
  if n = 0 then
    let m ← atOffset Reader.u32le b 4
    return ⟨op,detail,.big m⟩
  return ⟨op,detail,.standard n⟩

/-- Read exactly one body from the end of a fully validated packet. -/
def readBody (b : ByteArray) (i : Nat) : Result ByteArray :=
  atOffset (fun r => r.bytesN (b.size-i)) b i

/-- Return a field of the length supplied by the decoded operation schema,
checking both the amount and contents of padding. Preserve payload zeros. -/
def payload? (r : Request) (n : Nat) : Option ByteArray :=
  if r.body.size = n + pad4 n ∧ r.body.extract n r.body.size = zeros (pad4 n)
  then some (r.body.extract 0 n) else none

/-- The variable-length field is recovered even when it ends in zero bytes. -/
theorem payload_padded (op detail : UInt8) (data : ByteArray) :
    (padded op detail data).payload? data.size = some data := by
  have hs := (pad_size data).1
  rw [pad_eq] at hs
  simp only [payload?,padded,pad_eq,hs,true_and]
  rw [ByteArray.size_append] at hs
  rw [ByteArray.extract_append_eq_right rfl hs.symm,ByteArray.extract_append_eq_left rfl]
  simp

private theorem extends_body (w : Writer) (data : ByteArray) :
    w.Extends (w.bytes ++ data) := by
  constructor
  · simp [Writer.size]
  · intro i hi
    have hi' : i < w.bytes.size := hi
    simp [getElem?_def,hi']; omega

private theorem read8 (w : Writer) (x : UInt8) (b : ByteArray) (h : (w.u8 x).Extends b) :
    atOffset Reader.u8 b w.size = .ok x := by
  have hs := h.1
  rw [Writer.size_u8] at hs
  unfold atOffset
  rw [Reader.u8_write (w := w) (x := x) (by simp [Reader.ofBytesAt]; omega) hs h]
  rfl

private theorem read16 (w : Writer) (x : UInt16) (b : ByteArray) (h : (w.u16le x).Extends b) :
    atOffset Reader.u16le b w.size = .ok x := by
  have hs := h.1
  rw [Writer.size_u16le] at hs
  unfold atOffset
  rw [Reader.u16le_write (w := w) (x := x) (by simp [Reader.ofBytesAt]; omega) hs h]
  rfl

private theorem read32 (w : Writer) (x : UInt32) (b : ByteArray) (h : (w.u32le x).Extends b) :
    atOffset Reader.u32le b w.size = .ok x := by
  have hs := h.1
  rw [Writer.size_u32le] at hs
  unfold atOffset
  rw [Reader.u32le_write (w := w) (x := x) (by simp [Reader.ofBytesAt]; omega) hs h]
  rfl

private theorem prefix_fields (op detail : UInt8) (n : UInt16) (b : ByteArray)
    (h : ((((Writer.empty 8).u8 op).u8 detail).u16le n).Extends b) :
    atOffset Reader.u8 b 0 = .ok op ∧ atOffset Reader.u8 b 1 = .ok detail ∧
      atOffset Reader.u16le b 2 = .ok n := by
  have h16 := (Writer.extends_u16le _ n).trans h
  have h8 := (Writer.extends_u8 _ detail).trans h16
  exact ⟨read8 _ _ _ h8,read8 _ _ _ h16,read16 _ _ _ h⟩

/-- Reading the serialized header recovers both opcodes and the actual length form. -/
theorem read_header (op detail : UInt8) (l : Length) (data : ByteArray)
    (caps : Caps) (h : l.Fits caps) :
    readHeader ((header op detail l).bytes ++ data) = .ok ⟨op,detail,l⟩ := by
  have hb := extends_body (header op detail l) data
  cases l with
  | standard n =>
    have hn : n ≠ 0 := by
      intro he
      simp [Length.Fits,he] at h
    obtain ⟨a,b,c⟩ := prefix_fields op detail n _ hb
    simp [readHeader,a,b,c,hn,bind,Except.bind,pure,Except.pure]
  | big n =>
    let w := (((Writer.empty 8).u8 op).u8 detail).u16le 0
    have hx := (Writer.extends_u32le w n).trans hb
    obtain ⟨a,b,c⟩ := prefix_fields op detail 0 _ hx
    have d : atOffset Reader.u32le ((header op detail (.big n)).bytes ++ data) 4 = .ok n :=
      read32 w n _ hb
    simp [readHeader,a,b,c,d,bind,Except.bind,pure,Except.pure]

/-- Extracting the body at the checked header boundary preserves every byte. -/
theorem read_body (pre data : ByteArray) :
    readBody (pre ++ data) pre.size = .ok data := by
  let r := Reader.ofBytesAt (pre ++ data) pre.size "X11 request"
  have hp : r.pos = pre.size := by simp [r,Reader.ofBytesAt]
  have hs : r.stop = pre.size + data.size := ByteArray.size_append
  change (r.bytesN ((pre ++ data).size - pre.size)).map Prod.fst = _
  rw [ByteArray.size_append,Nat.add_sub_cancel_left,Reader.bytesN,Reader.take_pos _ _ _ (by omega)]
  simp only [hp,Except.map]
  rw [show r.bytes = pre ++ data from rfl,ByteArray.extract_append_eq_right rfl rfl]

end Request

/-- Decode exactly one message under the agreed framing and byte limits. -/
def decodeRequest (lim : Limits) (caps : Request.Caps) (bytes : ByteArray) : Result Request := do
  lim.check .displayReply bytes.size
  let h ← Request.readHeader bytes
  if h.opcode = 0 then throw (.malformed "X11 request" 0 "opcode zero")
  if ¬h.length.Fits caps then throw (.malformed "X11 request" 2 "invalid request length")
  if bytes.size ≠ 4*h.length.units then throw (.malformed "X11 request" 2 "length mismatch")
  let body ← Request.readBody bytes h.length.headerSize
  return ⟨h.opcode,h.detail,body⟩

/-- Every accepted encoding decodes without out-of-band body lengths. -/
theorem decodeRequest_encode (lim : Limits) (caps : Request.Caps) (r : Request) (b : ByteArray)
    (h : r.encode lim caps = .ok b) : decodeRequest lim caps b = .ok r := by
  obtain ⟨l,hl,rfl,hs⟩ := Request.encoded _ _ _ _ h
  obtain ⟨hop,hfit,_,hbound⟩ := Request.plan_ok _ _ _ _ _ hl
  have hc : lim.check .displayReply ((Request.header r.opcode r.detail l).bytes ++ r.body).size =
      .ok () := (Limits.check_eq_ok_iff ..).mpr (hs.symm ▸ hbound)
  have hb := Request.read_body (Request.header r.opcode r.detail l).bytes r.body
  rw [Request.header_size] at hb
  rw [hs] at hc
  simp only [decodeRequest,hc,bind,Except.bind,Request.read_header _ _ _ _ caps hfit,hop,
    hfit,hs,ne_eq,not_true_eq_false,↓reduceIte,hb,pure,Except.pure]

/-- The model also recovers an operation's unpadded final field, with its opcode and detail. -/
theorem decodeRequest_payload (lim : Limits) (caps : Request.Caps) (op detail : UInt8)
    (payload b : ByteArray) (h : Request.encodePayload lim caps op detail payload = .ok b) :
    ∃ r, decodeRequest lim caps b = .ok r ∧ r.opcode = op ∧ r.detail = detail ∧
      r.payload? payload.size = some payload := by
  rw [Request.encodePayload_eq] at h
  exact ⟨_,decodeRequest_encode _ _ _ _ h,rfl,rfl,Request.payload_padded ..⟩

/-- Wire-level facts for operation codecs. The parsed fields agree with the
request and the byte string ends with exactly the required zero suffix. -/
theorem Request.payload_wire (lim : Limits) (caps : Request.Caps) (op detail : UInt8)
    (data b : ByteArray) (h : Request.encodePayload lim caps op detail data = .ok b) :
    ∃ l, Request.readHeader b = .ok ⟨op,detail,l⟩ ∧
      b[0]? = some op ∧ b[1]? = some detail ∧ op ≠ 0 ∧
      l.Fits caps ∧ b.size = 4*l.units ∧ b.size ≤ lim.displayReply ∧
      b.size = l.headerSize + data.size + pad4 data.size ∧ pad4 data.size < 4 ∧
      b.extract l.headerSize (l.headerSize + data.size) = data ∧
      ∀ j < pad4 data.size, b[l.headerSize + data.size + j]? = some 0 := by
  rw [Request.encodePayload_eq] at h
  obtain ⟨l,hl,rfl,hs⟩ := Request.encoded _ _ _ _ h
  obtain ⟨ho,hf,_,hb⟩ := Request.plan_ok _ _ _ _ _ hl
  have hp := Request.pad_size data
  have hop := Request.opcode_bytes op detail l (Request.pad data)
  refine ⟨l,Request.read_header _ _ _ _ caps hf,hop.1,hop.2,ho,hf,hs,hs.symm ▸ hb,
    ?_,hp.2.1,?_,?_⟩
  · simp [Request.padded,Request.header_size,hp.1,Nat.add_assoc]
  · change ((Request.header op detail l).bytes ++ Request.pad data).extract _ _ = _
    rw [← Request.header_size op detail l,Request.pad_eq]
    simpa only [Nat.add_zero] using
      ((ByteArray.extract_append_size_add (a := (Request.header op detail l).bytes)
        (b := data ++ Request.zeros (pad4 data.size)) (i := 0) (j := data.size)).trans
        (ByteArray.extract_append_eq_left rfl))
  · intro j hj
    rw [← Request.header_size op detail l]
    exact Request.padding_byte _ _ _ hj

end LeanGtk.X11.Wire
