import LeanGtk.Backend.X11.Wire.GraphicsRequest

/-! # Typed X11 graphics (Plan.md §4.10 B-2) -/

namespace LeanGtk.Spec

open X11.Wire

/-- PRIMARY SPEC
The independent model reconstructs the original typed operation from an
accepted packet, including variable fields and opaque data (B-2). -/
def x11_graphics_roundtrip : Prop :=
  ∀ (lim : Limits) (caps : Request.Caps) (op : GraphicsRequest) (b : ByteArray),
    op.encode lim caps = .ok b → GraphicsRequest.decode lim caps b = .ok op

/-- PRIMARY SPEC
The operation's first byte matches its protocol opcode. The parsed header
matches the detail byte, counts the full packet in words within negotiated
limits, and the variable field has exactly the required zero suffix (B-2). -/
def x11_graphics_wire : Prop :=
  ∀ (lim : Limits) (caps : Request.Caps) (op : GraphicsRequest) (b : ByteArray),
    op.encode lim caps = .ok b →
      op.valid ∧ b[0]? = some op.opcode ∧ op.fields.WireLaw lim caps b

/-- PRIMARY SPEC
B-2. Packed ZPixmap transfers use four bytes per pixel with no left pad.
The standard or extended header precedes exactly twenty fixed body bytes
and the original image bytes, with no extra trailing data. -/
def x11_put_image : Prop :=
  ∀ lim caps format drawable gc w h x y left depth pixels b,
    GraphicsRequest.encode lim caps (.putImage format drawable gc w h x y left depth pixels)
      = .ok b →
    format = 2 ∧ left = 0 ∧ (depth = 24 ∨ depth = 32) ∧ pixels.size = 4 * w.toNat * h.toNat ∧
    ∃ l, Request.readHeader b = .ok ⟨72,2,l⟩ ∧
      b.size = l.headerSize + 20 + pixels.size ∧
      b.extract (l.headerSize + 20) b.size = pixels

end LeanGtk.Spec
