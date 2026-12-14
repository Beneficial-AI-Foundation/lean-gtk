import LeanGtk.Backend.X11.Present

/-! # X11 display transfer contracts (Plan.md §4.10 B-8, §4.3 R-10) -/

namespace LeanGtk.Spec
open X11.Present X11.Wire

/-- Read the packet header to locate the pixel suffix, independent of the tile metadata. -/
def packetPixels (b : ByteArray) : ByteArray :=
  match Request.readHeader b with
  | .ok ⟨_,_,len⟩ => b.extract (len.headerSize + 20) b.size
  | .error _ => {}

/-- Reassemble only the pixel bytes actually sent to the server. -/
def x11Payload (cs : Array Chunk) : ByteArray :=
  cs.foldl (fun b c => b ++ packetPixels c.packet) {}

/-- The transfer covers the exact source rectangle, each packet reconstructs its
intended ZPixmap operation, and the concatenated wire payload equals the upload. -/
def X11Sent (lim : Limits) (t : Target) (op : PresentOp) (cs : Array Chunk) : Prop :=
  Compatible t op ∧ Covers lim t op cs (area op) ∧
  (∀ c ∈ cs, GraphicsRequest.decode lim t.caps c.packet = .ok (c.request t)) ∧
  x11Payload cs = op.bytes

/-- PRIMARY SPEC
B-8. Chunking a native upload preserves geometry and the actual bytes on the
wire, including for horizontal splits and BIG-REQUESTS. -/
def x11_present : Prop :=
  ∀ lim t op cs, encode lim t op = .ok cs → X11Sent lim t op cs

/-- PRIMARY SPEC
B-8 with R-10. An empty native frame sends nothing. Otherwise the transmitted
pixels are exactly the server encoding of the surface in the clipped damage
rectangle, which includes every changed in-bounds pixel. -/
def x11_present_damage : Prop :=
  ∀ (lim : Limits) (t : Target) (s : Surface) (d : Damage) (cs : Array Chunk),
    s.Premul → X11.Present.damage lim t s d = .ok cs →
    (Presentation.upload t.format s d = #[] → cs = #[]) ∧
    (∀ op ∈ Presentation.upload t.format s d, X11Sent lim t op cs) ∧
    (∀ (x y : Int), s.InB x y → d.contains (x,y) →
      ∃ op ∈ Presentation.upload t.format s d, op.rect.contains ⟨x,y⟩ ∧
        x11Payload cs = Surface.rectBytes t.format s op.rect ∧
        let x0 := Surface.clipLo op.rect.x0 s.w
        let y0 := Surface.clipLo op.rect.y0 s.h
        let w := Surface.clipHi op.rect.x0 op.rect.x1 s.w - x0
        ∀ k, k < 4 → Buf.rd (x11Payload cs) (4 * ((y.toNat-y0)*w + (x.toNat-x0)) + k) =
          t.format.encodeRgba (s.get x y) k)

end LeanGtk.Spec
