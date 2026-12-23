import LeanGtk.Graphics.Fast.ImageRow

/-! # Closure-free rows of the span renderer (Plan.md §4.3 R-6, R-7, R-8, §4.12 P-1, §8.4)

`span_render` states that the renderer built from these rows equals its reference. -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-1, R-6, R-7. Painting one colour through a coverage mask into a rectangle with the fast rows
gives the whole surface of the reference: inside the rectangle, correctly rounded source-over of
the colour scaled by its coverage; outside, the old bytes. It holds for every surface, also with
bytes that are not premultiplied, and every rectangle, mask and colour. -/
def solid_rows : Prop :=
  ∀ (s : Surface) (r : IRect) (m : Mask) (c : Rgba), SolidRow.rows s r m c =
    s.mapRegion (.ofRect r) fun p d => over₈ (c.modulate (m.get p.1 p.2)) d

/-- PRIMARY SPEC
P-1, R-6, R-8. Drawing an image into a rectangle with the fast rows gives the whole surface of
the reference, which composites the nearest sample at every pixel. It holds for every surface and
image, also with bytes that are not premultiplied, every rectangle and every prepared
axis-aligned grid. -/
def image_rows : Prop :=
  ∀ (s : Surface) (r : IRect) (g : FastNearest.Grid) (img : Image), ImageRow.rows s r g img =
    s.mapRegion (.ofRect r) fun p d => over₈ (g.sample p img) d

/-- SECONDARY SPEC
P-1, R-8. With the identity grid the fast rows draw the untransformed image: each device pixel
is composited with the image pixel at the same coordinates. -/
def plain_image_rows : Prop :=
  ∀ (s : Surface) (r : IRect) (img : Image), ImageRow.rows s r ImageRow.identity img =
    s.mapRegion (.ofRect r) fun p d => over₈ (img.get p.1 p.2) d

end LeanGtk.Spec
