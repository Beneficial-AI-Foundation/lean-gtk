import LeanGtk.Graphics.RenderCounted

/-! # Work of the reference renderer (Plan.md §4.1 S-6) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Counting renderer operations leaves all output bytes unchanged. Work is bounded by the
clip rectangle count, clipped bounding-box dimensions, display nodes including clips and
glyphs, and the number of transformed vector edges. Raster draws include the scanline
filler's counted work. Geometry preparation, sampling and blur are primitive calls (S-6). -/
def render_work_bound : Prop :=
  ∀ (d : DisplayList) (clip : IRegion) (s : Surface),
    (renderCounted d clip s).1 = render d clip s ∧
    (renderCounted d clip s).2 ≤ RenderWork.bound d clip s

end LeanGtk.Spec
