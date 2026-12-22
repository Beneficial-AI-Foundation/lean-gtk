import LeanGtk.App.Fast.Frame

/-! # Reusable front presentation (Plan.md §8.4 R-4, P-1, P-3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
For every compatible front, reusing unchanged pixels and replaying the
upload rectangle yields all bytes of the fresh frame (P-3, R-4). -/
def incremental_frame_raster : Prop :=
  ∀ t b p, Presentation.reusable t b →
    Presentation.incrementalRaster t b p = Presentation.fresh t p.displayList

/-- PRIMARY SPEC
Incremental dispatch preserves the snapshot, front, damage, native
upload operations and all refusals of presentation (P-1, R-4). -/
def incremental_frame_present : Prop :=
  @Presentation.present = @Presentation.incrementalPresent

end LeanGtk.Spec
