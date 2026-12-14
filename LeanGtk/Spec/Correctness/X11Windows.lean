import LeanGtk.Backend.X11.Wire.WindowRequest

/-! # Typed X11 windows (Plan.md §4.10 B-2) -/

namespace LeanGtk.Spec

open X11.Wire

/-- PRIMARY SPEC
The independent model reconstructs the original typed operation from an
accepted packet, including variable fields and opaque data (B-2). -/
def x11_windows_roundtrip : Prop :=
  ∀ (lim : Limits) (caps : Request.Caps) (op : WindowRequest) (b : ByteArray),
    op.encode lim caps = .ok b → WindowRequest.decode lim caps b = .ok op

/-- PRIMARY SPEC
The operation's first byte matches its protocol opcode. The parsed header
matches the detail byte, counts the full packet in words within negotiated
limits, and the variable field has exactly the required zero suffix (B-2). -/
def x11_windows_wire : Prop :=
  ∀ (lim : Limits) (caps : Request.Caps) (op : WindowRequest) (b : ByteArray),
    op.encode lim caps = .ok b →
      op.valid ∧ b[0]? = some op.opcode ∧ op.fields.WireLaw lim caps b

end LeanGtk.Spec
