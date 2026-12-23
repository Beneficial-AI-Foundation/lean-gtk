import LeanGtk.Graphics.Fast.Layers
import LeanGtk.Graphics.Fast.SolidRow

/-! # Closure-free rows over borrowed coverage and cached layers
(Plan.md §4.3 R-6, R-7, §4.12 P-1, P-4, §8.4)

The parallel and scratch renderers and the layer compositor use these rows. That each of them
equals its reference is stated by `parallel_sequential`, `parallel_spans`, `raster_scratch_draw`
and `layers_composite`. -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-1, R-6, R-7. Painting one colour into a rectangle through a coverage window that lies in a
byte buffer, at any offset and with any distance between its rows, gives the whole surface of
the reference: source-over of the colour scaled by the coverage, with coverage zero outside the
window and past the end of the buffer. It holds for every surface, also with bytes that are not
premultiplied. -/
def cover_rows : Prop :=
  ∀ (s : Surface) (r : IRect) (k : SolidRow.Cover) (c : Rgba), SolidRow.rowsIn s r k c =
    s.mapRegion (.ofRect r) fun p d => over₈ (c.modulate (k.get p.1 p.2)) d

/-- PRIMARY SPEC
P-1, R-7. A reused buffer paints exactly like the mask that was written into it. Only the bytes
inside the window matter: the buffer can be larger than the mask, and the bytes before, between
and after the rows can be anything. -/
def cover_storage : Prop :=
  ∀ (s : Surface) (r : IRect) (m : Mask) (c : Rgba) (b : ByteArray) (offset stride : Nat),
    (∀ i j, i < m.w → j < m.h →
      Buf.rd b (offset + j*stride + i) = Buf.rd m.data (j*m.w + i)) →
    SolidRow.rowsIn s r ⟨m.x0,m.y0,m.w,m.h,b,offset,stride⟩ c = SolidRow.rows s r m c

/-- PRIMARY SPEC
P-1, P-4. In a band that starts at device row `oy`, painting through a moved mask reads, at row
`y` of the band, the mask at device row `y + oy`. The mask is not copied. -/
def cover_band : Prop :=
  ∀ (s : Surface) (r : IRect) (m : Mask) (oy : Nat) (c : Rgba),
    SolidRow.rowsIn s r (.ofMask m oy) c =
      s.mapRegion (.ofRect r) fun p d => over₈ (c.modulate (m.get p.1 (p.2+oy))) d

/-- PRIMARY SPEC
P-1, R-6. Blending a layer image with one opacity into a rectangle with the fast rows gives the
whole surface of the reference, for every surface and image, also with bytes that are not
premultiplied, and every rectangle, position and opacity. -/
def layer_rows : Prop :=
  ∀ (s : Surface) (q : IRect) (x0 y0 : Int) (img : Image) (a : UInt8),
    Layers.layerRows s q x0 y0 img a = s.mapRegion (.ofRect q) fun p d =>
      over₈ ((img.get (p.1-x0) (p.2-y0)).modulate a) d

/-- PRIMARY SPEC
P-1, R-6. Compositing a prepared layer reads its image once per pixel of the clipped layer box
and scales it once by the group opacity. This holds for every clip region and every destination,
also one that is not premultiplied, while `layers_composite` assumes a premultiplied one. -/
def layer_composite_any : Prop :=
  ∀ {d : DisplayList} (p : Layers.Prepared d) (region : IRegion) (s : Surface),
    p.composite region s = s.mapRegion (region ∩ .ofRect p.entry.box) fun q c =>
      over₈ ((p.entry.image.get (q.1-p.entry.box.x0) (q.2-p.entry.box.y0)).modulate p.alpha) c

end LeanGtk.Spec
