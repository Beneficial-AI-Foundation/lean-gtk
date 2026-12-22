import LeanGtk.Core.Geom
import LeanGtk.Core.Region

/-!
# Geometry: rectangle and region algebra (Plan.md §4.2 G-1)

Statements about half-open rectangles (`GRect`) and finite unions of rectangles (`GRegion`).
Each statement quantifies over every coordinate type (`Coord`), so it holds both for logical
rectangles (`Rect`, `Region`: `Len` coordinates) and for device rectangles (`IRect`,
`IRegion`: `Int` coordinates).

How G-1 is read here:

* `a ∪ b` on rectangles is the bounding hull (a union of two rectangles is not a rectangle);
  `a ⊆ b` means every point of `a` lies in `b`.
* "Empty rectangles have one normal form": every empty rectangle normalises to
  `GRect.empty`; `∩`, `∪` and `normalize` return rectangles in normal form; and two
  rectangles in normal form with the same points are equal. So `∩` is commutative,
  associative and idempotent as equations between rectangles, not just between point sets;
  idempotence holds for rectangles in normal form (`a ∩ a` is `a.normalize` in general).
-/

namespace LeanGtk.Spec

open LeanGtk

/-- PRIMARY SPEC
A point lies in the intersection of two rectangles exactly when it lies in both (G-1). -/
def rect_inter_contains : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (a b : GRect α) (p : GPoint α), (a ∩ b).contains p ↔ a.contains p ∧ b.contains p

/-- PRIMARY SPEC
Intersection of rectangles is commutative: `a ∩ b` and `b ∩ a` are the same rectangle (G-1). -/
def rect_inter_comm : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (a b : GRect α), a ∩ b = b ∩ a

/-- PRIMARY SPEC
Intersection of rectangles is associative: `(a ∩ b) ∩ c` and `a ∩ (b ∩ c)` are the same
rectangle (G-1). -/
def rect_inter_assoc : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (a b c : GRect α), a ∩ b ∩ c = a ∩ (b ∩ c)

/-- PRIMARY SPEC
Intersection of rectangles is idempotent: `a ∩ a` is the normal form of `a`, hence `a`
itself for every rectangle in normal form (G-1). -/
def rect_inter_idempotent : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (a : GRect α), a ∩ a = a.normalize ∧ (a.IsNormal → a ∩ a = a)

/-- PRIMARY SPEC
Each rectangle lies inside the union (bounding hull) of itself and any other rectangle:
`a ⊆ a ∪ b` and `b ⊆ a ∪ b` (G-1). -/
def rect_subset_union : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (a b : GRect α), a ⊆ a ∪ b ∧ b ⊆ a ∪ b

/-- SECONDARY SPEC
The union of two rectangles is the smallest rectangle containing both: any rectangle that
contains `a` and `b` contains `a ∪ b` (G-1). -/
def rect_union_least : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (a b c : GRect α), a ⊆ c → b ⊆ c → a ∪ b ⊆ c

/-- PRIMARY SPEC
Empty rectangles have one normal form: every rectangle with no width or no height normalises
to the all-zero rectangle `GRect.empty`, and normalising keeps the points of a rectangle (G-1). -/
def rect_empty_normal_form : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (a : GRect α), (a.IsEmpty → a.normalize = GRect.empty) ∧
      ∀ p, a.normalize.contains p ↔ a.contains p

/-- PRIMARY SPEC
Intersection, union and normalisation always return rectangles in normal form (non-empty, or
exactly `GRect.empty`) (G-1). -/
def rect_ops_normal : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (a b : GRect α), (a ∩ b).IsNormal ∧ (a ∪ b).IsNormal ∧ a.normalize.IsNormal

/-- PRIMARY SPEC
Two rectangles in normal form that contain the same points are the same rectangle: the normal
form of a set of points is unique (G-1). -/
def rect_normal_unique : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (a b : GRect α), a.IsNormal → b.IsNormal → (∀ p, a.contains p ↔ b.contains p) → a = b

/-- PRIMARY SPEC
A point lies in the union of two regions exactly when it lies in one of them (G-1). -/
def region_union_contains : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (r s : GRegion α) (p : GPoint α), (r ∪ s).contains p ↔ r.contains p ∨ s.contains p

/-- PRIMARY SPEC
A point lies in the intersection of two regions exactly when it lies in both (G-1). -/
def region_inter_contains : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (r s : GRegion α) (p : GPoint α), (r ∩ s).contains p ↔ r.contains p ∧ s.contains p

/-- PRIMARY SPEC
A point lies in the difference `r \ s` of two regions exactly when it lies in `r` and not in
`s` (G-1). -/
def region_diff_contains : Prop :=
  ∀ {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]
    (r s : GRegion α) (p : GPoint α), (r \ s).contains p ↔ r.contains p ∧ ¬ s.contains p

end LeanGtk.Spec
