import LeanGtk.Core.Fast.Region

/-! # Banded region simulation (Plan.md §4.2 G-1, §8.4 P-2) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Converting any list of rectangles yields disjoint ordered bands and preserves
the point set, including at shared edges and negative coordinates (P-2, G-1). -/
def fastRegion_ofRegion : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (r : GRegion α), (FastRegion.ofRegion r).Valid ∧
    ∀ p, (FastRegion.ofRegion r).toRegion.contains p ↔ r.contains p

/-- PRIMARY SPEC
Union, intersection and subtraction preserve the band invariant and simulate
the three list operations point for point (P-2, G-1). -/
def fastRegion_ops : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (a b : FastRegion α),
    (a ∪ b).Valid ∧ (a ∩ b).Valid ∧ (a \ b).Valid ∧
    ∀ p, ((a ∪ b).toRegion.contains p ↔ (a.toRegion ∪ b.toRegion).contains p) ∧
      ((a ∩ b).toRegion.contains p ↔ (a.toRegion ∩ b.toRegion).contains p) ∧
      ((a \ b).toRegion.contains p ↔ (a.toRegion \ b.toRegion).contains p)

/-- PRIMARY SPEC
Translation preserves ordered bands and yields exactly the translated list (P-2). -/
def fastRegion_translate : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (a : FastRegion α) d, a.Valid → (a.translate d).Valid ∧
    (a.translate d).toRegion = a.toRegion.translate d

/-- PRIMARY SPEC
Early-exit point queries and constant-time emptiness agree with the list
representation on valid bands (P-2, G-1). -/
def fastRegion_queries : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (a : FastRegion α), a.Valid → a.isEmpty = a.toRegion.isEmpty ∧
    ∀ p, a.contains p = decide (a.toRegion.contains p)

end LeanGtk.Spec
