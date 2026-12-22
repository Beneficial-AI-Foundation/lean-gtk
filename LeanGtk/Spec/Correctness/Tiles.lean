import LeanGtk.Graphics.Fast.Tiles

/-! # Pixel partition and bounded tile reuse (Plan.md §4.3 R-7, §8.4 P-2, P-3) -/

namespace LeanGtk.Spec
open Tiles

/-- PRIMARY SPEC
A pixel belongs to a clipped tile exactly when the grid assigns it that
key. No out-of-bounds pixel has a key (R-7, P-2). -/
def tiles_partition : Prop :=
  ∀ (g : Grid) (k : Key) x y, (g.rect k).contains ⟨x,y⟩ ↔
    0 ≤ x ∧ x < g.w ∧ 0 ≤ y ∧ y < g.h ∧ (x.toNat/g.side,y.toNat/g.side) = k

/-- PRIMARY SPEC
A read succeeds exactly on a located, cached key and returns the source
colour. Insertion at positive
capacity immediately returns the new tile for its key (P-2, P-3). -/
def tiles_coherent : Prop :=
  ∀ {g pixels capacity} (c : Cache g pixels capacity),
    (∀ x y, c.read x y = ((g.locate x y).bind c.lookup).map (fun _ => pixels x y)) ∧
    (∀ e, 0 < capacity → (c.insert e).lookup e.key = some e)

/-- PRIMARY SPEC
The actual retained RGBA payload never exceeds the capacity in full
square tiles, including after replacement and retention (P-2, P-3). -/
def tiles_bounded : Prop :=
  ∀ {g pixels capacity} (c : Cache g pixels capacity),
    (c.entries.map fun e => e.image.bytes.size).sum ≤ capacity * (4*g.side*g.side)

end LeanGtk.Spec
