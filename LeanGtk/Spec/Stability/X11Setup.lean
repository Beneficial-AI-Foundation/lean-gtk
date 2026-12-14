import LeanGtk.Backend.X11.Wire.Setup

/-! # X11 setup bounds (Plan.md §4.10 B-1) -/

namespace LeanGtk.Spec

open X11.Wire.Setup

/-- PRIMARY SPEC
B-1. A successful setup reply consumes exactly its aggregate wire size,
including nested formats, screens, depths and visuals. It advances at least
eight bytes, leaving the next message untouched. The frame fits both the
input window and the display budget. -/
def x11_setup_frame : Prop :=
  ∀ lim r s reply, read lim r = .ok (reply,s) →
    r.Step reply.wireSize s ∧ 8 ≤ reply.wireSize ∧
    reply.wireSize ≤ r.remaining ∧ reply.wireSize ≤ lim.displayReply ∧
    s.remaining < r.remaining ∧
    ∃ words : UInt16, reply.wireSize = 8 + 4 * words.toNat

/-- PRIMARY SPEC
B-1. The exact setup decoder accepts no trailing bytes. Its complete output,
measured in protocol bytes, lies within the configured display budget. -/
def x11_setup_decode : Prop :=
  ∀ lim bytes reply, decode lim bytes = .ok reply →
    reply.wireSize = bytes.size ∧ 8 ≤ bytes.size ∧ bytes.size ≤ lim.displayReply

/-- PRIMARY SPEC
B-1. The client setup has a twelve-byte header and separately padded fields.
The lengths are representable without truncation and the result is bounded. -/
def x11_setup_request : Prop :=
  ∀ lim name data bytes, request lim name data = .ok bytes →
    name.size ≤ 65535 ∧ data.size ≤ 65535 ∧
    bytes.size = 12 + paddedSize name.size + paddedSize data.size ∧
    bytes.size % 4 = 0 ∧ bytes.size ≤ lim.displayReply

end LeanGtk.Spec
