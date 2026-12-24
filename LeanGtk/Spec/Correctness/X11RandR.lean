import LeanGtk.Backend.X11.RandR

/-! # RandR request contracts (Plan.md §4.10 B-2)

The statement is about our encoder and a model of the server's decoder, which reads the fields
of the protocol one by one. The first question, whether the server has the extension at all, is
an ordinary core request (`x11_graphics_roundtrip`).
-/

namespace LeanGtk.Spec
open X11 X11.Wire X11.RandR

/-- PRIMARY SPEC
B-2. Every encoded RandR request has the negotiated major opcode, its minor opcode and an exact
length. The model of the server's decoder recovers from its bytes the operation and, where the
request names one, the root window. Only the version question is sent before the server has
answered that it speaks version 1.5. -/
def x11_randr_requests : Prop :=
  ∀ (lim : Limits) (caps : Request.Caps) (e : Extension) (root : UInt32) (v : Option Version)
    (op : Operation) (b : ByteArray),
    encode lim caps e root v op = .ok b →
    b[0]? = some e.opcode ∧ b[1]? = some op.minor ∧ b.size ≤ lim.displayReply ∧
    (op.fields e.opcode root).WireLaw lim caps b ∧
    decodeOperation lim caps e b =
      .ok (match op with | .queryVersion => none | _ => some root, op) ∧
    (op ≠ .queryVersion → ∃ version, v = some version ∧ version.supported)

end LeanGtk.Spec
