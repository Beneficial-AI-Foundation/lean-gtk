import LeanGtk.Graphics.Fast.Fill

/-! # Sparse scanline coverage (Plan.md §4.3 R-7, §8.4 P-1) -/

namespace LeanGtk.Spec
open Raster

/-- PRIMARY SPEC
Adding a clipped subpixel span stores at most four new changes and preserves
all observed coverage prefixes of the dense accumulator (R-7, P-1). -/
def sparse_fill_span : Prop :=
  ∀ w xs acc, Sparse.Matches w xs acc → ∀ a b,
    (Sparse.addSpan xs w a b).length ≤ xs.length + 4 ∧
    Sparse.Matches w (Sparse.addSpan xs w a b) (addSpan acc w a b)

/-- PRIMARY SPEC
Expanding the constant runs writes exactly the dense row, preserving every
byte already in the output (R-7, P-1). -/
def sparse_fill_runs : Prop :=
  ∀ w xs acc, Sparse.Matches w xs acc → ∀ S out,
    Sparse.pushRow xs S w out = pushRow acc S w 0 0 out

/-- PRIMARY SPEC
The sparse filler returns exactly the same mask as the dense filler for
both fill rules, all input edges, clips and configurations (P-1). -/
def sparse_fill_mask : Prop := @Sparse.fill = @fill

/-- PRIMARY SPEC
Every pixel of the sparse mask equals the mean inside length rounded
according to the coverage specification (R-7, P-1). -/
def sparse_fill_coverage : Prop :=
  ∀ edges rule clip cfg x y,
    (Sparse.fill edges rule clip cfg).get x y = Coverage.spec edges rule clip cfg x y

end LeanGtk.Spec
