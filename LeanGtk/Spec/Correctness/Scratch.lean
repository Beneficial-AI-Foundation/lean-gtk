import LeanGtk.Graphics.Fast.Scratch

/-! # Raster scratch storage (Plan.md §4.3 R-6, R-7, §8.4 P-1) -/

namespace LeanGtk.Spec
open RasterScratch

/-- PRIMARY SPEC
Whatever bytes the scratch held before, and however many, the front of the
storage after a fill is byte for byte the reference coverage mask. The storage
grows only when the mask does not fit, and then only to the size of the mask
(R-7, P-1). -/
def raster_scratch_coverage : Prop :=
  ∀ cfg scratch edges rule clip,
    let es := Raster.sortEdges edges
    let bytes := coverage cfg scratch es rule (Raster.maskRect es clip)
    let mask := Raster.fill edges rule clip cfg
    bytes.size = max scratch.bytes.size mask.data.size ∧
      ∀ i, i < mask.data.size → Buf.rd bytes i = Buf.rd mask.data i

/-- PRIMARY SPEC
Drawing a shape with any incoming scratch, of any size and content, gives
exactly the surface of the reference draw, which fills a fresh mask and
composites the paint through it (R-6, R-7, P-1). -/
def raster_scratch_draw : Prop :=
  ∀ lim cfg scratch d s, (draw lim cfg scratch d s).1 = drawRef cfg d s

/-- PRIMARY SPEC
A sequence of draws of any sizes that hands one scratch from each draw to the
next gives exactly the surface of the same sequence of reference draws, for
any scratch at the start (P-1). -/
def raster_scratch_sequence : Prop :=
  ∀ lim cfg scratch ds s, (drawAll lim cfg scratch ds s).1 = drawAllRef cfg ds s

/-- PRIMARY SPEC
On a premultiplied surface, filling a list of paths with one scratch gives
exactly the surface that the reference renderer gives for the display list of
those fills, for any scratch at the start (R-0, P-1). -/
def raster_scratch_render : Prop :=
  ∀ lim scratch clip (fs : List (Path × FillRule × Paint)) (s : Surface), s.Premul →
    (drawAll lim {} scratch (fs.map (ofFill clip)) s).1 =
      render (.container (fs.map fun f => .fill f.1 f.2.1 f.2.2)) clip s

/-- PRIMARY SPEC
The number of bytes kept after a draw is the larger of the incoming storage and
the mask, or zero when that exceeds 64 full-width rows. So one huge draw, or a
huge incoming scratch, is not kept. The count is the length of the buffer, not
the capacity chosen by the runtime (P-1). -/
def raster_scratch_retained : Prop :=
  ∀ lim cfg scratch d s,
    let bytes := (draw lim cfg scratch d s).2.bytes
    let wanted := max scratch.bytes.size (need d s)
    bytes.size = (if wanted ≤ 64 * lim.side then wanted else 0) ∧ bytes.size ≤ 64 * lim.side

/-- PRIMARY SPEC
After any nonempty sequence of draws the scratch holds at most 64 full-width
rows, for any scratch at the start. An empty sequence keeps a scratch that was
already within that limit (P-1). -/
def raster_scratch_sequence_retained : Prop :=
  ∀ lim cfg scratch ds s, ds ≠ [] ∨ scratch.bytes.size ≤ 64 * lim.side →
    (drawAll lim cfg scratch ds s).2.bytes.size ≤ 64 * lim.side

end LeanGtk.Spec
