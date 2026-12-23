import LeanGtk.Graphics.Fast.Fill

/-! # Small arrays in the filler (Plan.md §4.3 R-7, §8.4 P-1) -/

namespace LeanGtk.Spec
open Raster

/-- PRIMARY SPEC
Sorting by insertion gives the same array as the merge sort for every array and every
integer key. Entries with equal keys keep their order in both (P-1). -/
def small_sort : Prop :=
  ∀ (α : Type) (key : α → Int) (xs : Array α),
    SmallSort.sortBy key xs = xs.mergeSort (fun a b => key a ≤ key b)

/-- PRIMARY SPEC
The crossings of every sample line and the order of the edges are those of the
reference filler, for all edges and heights (R-7, P-1). -/
def small_sort_filler : Prop :=
  SmallSort.crossings = crossings ∧ SmallSort.sortEdges = sortEdges

/-- PRIMARY SPEC
Rows drawn with one reused accumulator, stored into a buffer of the final size, are the
bytes of the reference rows for all edges, widths, heights and sample counts (R-7, P-1). -/
def dense_rows : Prop :=
  ∀ rule es S w bx h y0,
    Dense.coverage rule es S w bx h y0 = (rowLoop rule es S w bx h y0 {}).out

/-- PRIMARY SPEC
Sparse rows with long runs copied from constant blocks are the bytes of the reference rows
for all edges, widths, heights and sample counts. So the width at which the filler changes
from dense to sparse rows never shows in a mask (R-7, P-1). -/
def sparse_rows : Prop :=
  ∀ rule es S w bx h y0,
    Sparse.sparseCoverage rule es S w bx h y0 = (rowLoop rule es S w bx h y0 {}).out

end LeanGtk.Spec
