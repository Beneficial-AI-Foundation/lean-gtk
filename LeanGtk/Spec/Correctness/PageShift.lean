import LeanGtk.Graphics.Fast.PageShift

/-! # Whole-pixel translation of image lists (Plan.md §4.3 R-7, §8.4 P-3) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Spec

/-- PRIMARY SPEC
A detected page shift preserves the ordered colour operation on the entire
viewport overlap, for every background (R-7, P-3). -/
def page_shift_overlap : Prop :=
  ∀ {view a b dy}, PageShift.detect view a b = some dy →
    ∀ x y, view.contains ⟨x,y⟩ → view.contains ⟨x,y-dy⟩ →
      ∀ bg, ⟦a⟧ (x,y-dy) bg = ⟦b⟧ (x,y) bg

/-- PRIMARY SPEC
A detected shift can reuse the previous frame with a clipped painter.
The final surface equals a fresh render byte for byte (R-7, P-1, P-3). -/
def page_shift_frame : Prop :=
  ∀ {a b} (paint : Scroll.Painter b) bg (s : Surface) (hp : s.Premul),
    s = frame a bg s → ∀ {dy}, PageShift.detect s.bounds a b = some dy →
      Scroll.raster paint bg s hp dy = frame b bg s

end LeanGtk.Spec
