import LeanGtk.Backend.X11.Wire.RequestModel

/-! # X11 request framing (Plan.md §4.10 B-2) -/

namespace LeanGtk.Spec

open X11.Wire

/-- PRIMARY SPEC
Every successful encoding of a complete wire body decodes to the original
request without supplying an out-of-band size or length form (B-2). -/
def x11_request_roundtrip : Prop :=
  ∀ (lim : Limits) (caps : Request.Caps) (r : Request) (b : ByteArray),
    r.encode lim caps = .ok b → decodeRequest lim caps b = .ok r

/-- PRIMARY SPEC
In both length forms, major opcode and detail occupy the first two bytes.
The decoded length is legal under negotiation, counts all header words and
equals the exact packet size. The original payload is preserved, followed
only by the required zero padding (B-2). -/
def x11_request_fields : Prop :=
  ∀ (lim : Limits) (caps : Request.Caps) (op detail : UInt8) (data b : ByteArray),
    Request.encodePayload lim caps op detail data = .ok b →
    ∃ l, Request.readHeader b = .ok ⟨op,detail,l⟩ ∧
      b[0]? = some op ∧ b[1]? = some detail ∧ op ≠ 0 ∧
      l.Fits caps ∧ b.size = 4*l.units ∧ b.size ≤ lim.displayReply ∧
      b.size = l.headerSize + data.size + pad4 data.size ∧ pad4 data.size < 4 ∧
      b.extract l.headerSize (l.headerSize + data.size) = data ∧
      ∀ j < pad4 data.size, b[l.headerSize + data.size + j]? = some 0

/-- PRIMARY SPEC
An operation-specific field count distinguishes payload bytes from padding.
The model decoder and that projection recover the original data, even when
the final payload bytes are zeros (B-2). -/
def x11_request_payload : Prop :=
  ∀ (lim : Limits) (caps : Request.Caps) (op detail : UInt8) (data b : ByteArray),
    Request.encodePayload lim caps op detail data = .ok b →
    ∃ r, decodeRequest lim caps b = .ok r ∧ r.opcode = op ∧ r.detail = detail ∧
      r.payload? data.size = some data

end LeanGtk.Spec
