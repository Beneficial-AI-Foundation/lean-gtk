import LeanGtk.Graphics.Fast.Solid

/-! # Bulk constant colour operations (Plan.md §4.3 R-1, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
A packed solid run contains exactly four RGBA bytes per pixel, with
the supplied premultiplied colour repeated in every position (P-1). -/
def fast_solid_row : Prop :=
  ∀ w c, (FastSolid.row w c).size = 4*w ∧
    ∀ j, j < 4*w → Buf.rd (FastSolid.row w c) j = c.chan (j%4)

/-- PRIMARY SPEC
Bulk row replication builds exactly the constant image, including empty
dimensions and partially transparent colours (P-1). -/
def fast_solid_image : Prop :=
  ∀ w h c, FastSolid.image w h c = Image.ofFn w h (fun _ _ => c)

/-- PRIMARY SPEC
Bulk rectangle replacement preserves the entire reference surface,
including raw bytes outside the clipped span on each row (P-1). -/
def fast_solid_fill : Prop :=
  FastSolid.fillRect = Surface.fillRect

end LeanGtk.Spec
