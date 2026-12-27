import LeanGtk.Backend.X11.Wire.Xkb

/-! # Messages of the XKB extension (Plan.md §4.10 B-1, B-2)

The statements are about our encoder, our decoders and a model of the server's decoder. That a
real server accepts these bytes is a matter for tests on a real display.
-/

namespace LeanGtk.Spec
open Bytes X11 X11.Wire X11.Xkb

/-- PRIMARY SPEC
B-2. Every encoded XKB request has the negotiated major opcode, its minor opcode and an exact
length within the negotiated maximum. The model of the server's decoder recovers all its fields
from the bytes. -/
def x11_xkb_requests : Prop :=
  ∀ (lim : Limits) (caps : Request.Caps) (e : Extension) (op : Operation) (b : ByteArray),
    op.encode lim caps e = .ok b →
    b[0]? = some e.opcode ∧ b[1]? = some op.minor ∧ b.size ≤ lim.displayReply ∧
    (∃ l, Request.readHeader b = .ok ⟨e.opcode,op.minor,l⟩ ∧ l.Fits caps ∧
      b.size = 4*l.units) ∧
    Operation.decode lim caps e b = .ok op

/-- PRIMARY SPEC
B-2. With valid extension codes and room for 16 bytes, the two requests that the client sends
are always encoded. `UseExtension` asks for version 1.0 in 8 bytes. `SelectEvents` asks in 16
bytes for every `NewKeyboardNotify` and `MapNotify` of the core keyboard. -/
def x11_xkb_request_bytes : Prop :=
  ∀ (lim : Limits) (caps : Request.Caps) (e : Extension), e.valid → 16 ≤ lim.displayReply →
    4 ≤ caps.standard.toNat →
    (Operation.useExtension).encode lim caps e = .ok ⟨#[e.opcode,0,2,0,1,0,0,0]⟩ ∧
    (Operation.selectEvents).encode lim caps e =
      .ok ⟨#[e.opcode,1,4,0,0,1,3,0,0,0,3,0,0xff,0,0xff,0]⟩

/-- PRIMARY SPEC
B-1. Reading the reply to `UseExtension` consumes exactly 32 bytes and always makes progress.
The result, a version or an error, is the same for any two inputs that have the same 32 bytes at
the same position, so no byte outside the reply is used. A reply is accepted only if its tag,
answer, sequence number, zero length and version are the bytes that the server writes for the
version read. Every reply in the server's layout is recovered, whatever follows it. -/
def x11_xkb_reply : Prop :=
  (∀ (n : UInt16) (r s : Reader) (v : Version), readVersion n r = .ok (v,s) →
    r.Step 32 s ∧ s.remaining < r.remaining) ∧
  (∀ (n : UInt16) (r s : Reader), r.source = s.source → r.pos = s.pos → 32 ≤ r.remaining →
    32 ≤ s.remaining → (∀ i < 32, r.bytes[r.pos+i]? = s.bytes[r.pos+i]?) →
    (readVersion n r).map Prod.fst = (readVersion n s).map Prod.fst) ∧
  (∀ (n : UInt16) (r s : Reader) (v : Version), readVersion n r = .ok (v,s) →
    ∀ i < 12, r.bytes[r.pos+i]? = (v.reply n).bytes[i]?) ∧
  (∀ (v : Version) (n : UInt16) (rest : ByteArray),
    ∃ s, readVersion n (.ofBytes ((v.reply n).bytes ++ rest)) = .ok (v,s) ∧
      s.remaining = rest.size)

/-- PRIMARY SPEC
B-1. The decoder of events answers with a kind exactly when the extension's codes are valid, the
event has 32 bytes, its first byte is the extension's event code without the mark of a client's
`SendEvent`, and its second byte is that kind. The kinds are `NewKeyboardNotify` (0) and
`MapNotify` (1). The other 30 bytes have no influence. -/
def x11_xkb_events : Prop :=
  ∀ (e : Extension) (b : ByteArray) (n : Notice),
    decodeNotice e b = some n ↔
      e.valid ∧ b.size = 32 ∧ b[0]? = some e.firstEvent ∧ e.firstEvent < 128 ∧
        b[1]? = some n.kind

/-- PRIMARY SPEC
B-1. The same for an event whose first byte the core decoder has already split: a kind is
answered exactly for the extension's code, an event that no client sent, and one of the two
kinds. -/
def x11_xkb_event_parts : Prop :=
  ∀ (e : Extension) (code : UInt8) (sent : Bool) (kind : UInt8) (n : Notice),
    notice? e code sent kind = some n ↔
      e.valid ∧ sent = false ∧ code = e.firstEvent ∧ kind = n.kind

end LeanGtk.Spec
