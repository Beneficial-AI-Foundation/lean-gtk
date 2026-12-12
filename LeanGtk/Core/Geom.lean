import LeanGtk.Core.Len

/-!
# Points, sizes, rectangles and insets (Plan.md §3.5, §4.2 G-1)

The geometry types are generic over a **coordinate type** `α` with a `Coord α` instance: an
order-embedding `key : α → Int` that commutes with `min`, `max`, `+`, `-` and `0`. Two
coordinate types are provided, and every theorem holds for both:

* `Len` (logical lengths, 1/64 logical px, Plan.md §3.5): `Point`, `Size`, `Rect`, `Insets`;
* `Int` (device pixels or device subpixels): `IPoint`, `ISize`, `IRect`, `IInsets`, the pixel
  rectangles of surfaces, damage and culling.

Rectangles are **half-open**, stored by their corners: `r.contains p ↔ x0 ≤ p.x < x1 ∧
y0 ≤ p.y < y1`. A rectangle is empty when `x1 ≤ x0` or `y1 ≤ y0`; the **normal form** of
every empty rectangle is `GRect.empty` (all corners `0`), and `normalize` maps a rectangle to
its normal form. A rectangle is `IsNormal` when it is non-empty or equal to `empty`; normal
rectangles are equal exactly when they contain the same points (`eq_of_contains_iff`).

Operations:

* `a ∩ b` (`GRect.inter`): intersection, always in normal form; commutative, associative and
  idempotent on normal rectangles as an equation of structures (G-1).
* `a ∪ b` (`GRect.hull`): the **bounding hull** — the smallest rectangle containing both; an
  empty operand is ignored. `a ⊆ a ∪ b` and `b ⊆ a ∪ b` (G-1). Always in normal form.
* `a ⊆ b` (`GRect.Subset`): every point of `a` lies in `b`.
* `translate`, `inset` and `ofOriginSize` are plain corner arithmetic: they do not normalise,
  so a zero-size frame keeps its position (layout needs that).

The finite unions of rectangles (`Region`) live in `Core/Region.lean`.
-/

set_option linter.unusedSectionVars false

namespace LeanGtk

/-- A coordinate type: an order embedding `key` into `Int` that commutes with `min`, `max`,
`+`, `-` and `0`. Every geometry theorem is proved once, through `key`, for all coordinate
types. -/
class Coord (α : Type) [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] where
  /-- The integer a coordinate stands for. -/
  key : α → Int
  /-- `key` is injective. -/
  key_inj : ∀ a b : α, key a = key b → a = b
  /-- `≤` compares keys. -/
  le_iff : ∀ a b : α, a ≤ b ↔ key a ≤ key b
  /-- `<` compares keys. -/
  lt_iff : ∀ a b : α, a < b ↔ key a < key b
  /-- `key` commutes with `min`. -/
  key_min : ∀ a b : α, key (min a b) = min (key a) (key b)
  /-- `key` commutes with `max`. -/
  key_max : ∀ a b : α, key (max a b) = max (key a) (key b)
  /-- `key` commutes with `+`. -/
  key_add : ∀ a b : α, key (a + b) = key a + key b
  /-- `key` commutes with `-`. -/
  key_sub : ∀ a b : α, key (a - b) = key a - key b
  /-- `key 0 = 0`. -/
  key_zero : key 0 = 0
  /-- The coordinate with a given key (`key` is onto). -/
  ofKey : Int → α
  /-- `ofKey` is a right inverse of `key`. -/
  key_ofKey : ∀ n : Int, key (ofKey n) = n

/-- Logical lengths are coordinates; the key is the count of 1/64 px. -/
instance : Coord Len where
  key := Len.units
  key_inj a b h := by cases a; cases b; simp_all
  le_iff _ _ := Iff.rfl
  lt_iff _ _ := Iff.rfl
  key_min a b := by
    show (if a ≤ b then a else b).units = _
    by_cases h : a ≤ b
    · simp only [h, ite_true]; rw [Len.le_iff] at h; omega
    · simp only [h, ite_false]; rw [Len.le_iff] at h; omega
  key_max a b := by
    show (if a ≤ b then b else a).units = _
    by_cases h : a ≤ b
    · simp only [h, ite_true]; rw [Len.le_iff] at h; omega
    · simp only [h, ite_false]; rw [Len.le_iff] at h; omega
  key_add _ _ := rfl
  key_sub _ _ := rfl
  key_zero := rfl
  ofKey n := ⟨n⟩
  key_ofKey _ := rfl

/-- Integers (device pixels, subpixels) are coordinates; the key is the identity. -/
instance : Coord Int where
  key := id
  key_inj _ _ h := h
  le_iff _ _ := Iff.rfl
  lt_iff _ _ := Iff.rfl
  key_min _ _ := rfl
  key_max _ _ := rfl
  key_add _ _ := rfl
  key_sub _ _ := rfl
  key_zero := rfl
  ofKey n := n
  key_ofKey _ := rfl

section CoordLemmas

variable {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]

/-- `≤` on a coordinate type is decided through `key`. Low priority: a concrete type's own
instance wins. -/
instance (priority := low) Coord.decLe (a b : α) : Decidable (a ≤ b) :=
  decidable_of_iff _ (Coord.le_iff a b).symm

/-- `<` on a coordinate type is decided through `key`. -/
instance (priority := low) Coord.decLt (a b : α) : Decidable (a < b) :=
  decidable_of_iff _ (Coord.lt_iff a b).symm

/-- Coordinates are equal exactly when their keys are. -/
theorem Coord.eq_iff (a b : α) : a = b ↔ Coord.key a = Coord.key b :=
  ⟨fun h => h ▸ rfl, Coord.key_inj a b⟩

end CoordLemmas

/-- `coord_omega α` rewrites every comparison and operation on the coordinate type `α` into
`Int` keys, then calls `omega`. The type is explicit so the rewriting stops at `Int` (which is
itself a coordinate type). -/
macro "coord_omega " t:term:max : tactic =>
  `(tactic| (simp only [Coord.le_iff (α := $t), Coord.lt_iff (α := $t), Coord.key_min (α := $t),
      Coord.key_max (α := $t), Coord.key_add (α := $t), Coord.key_sub (α := $t),
      Coord.key_zero (α := $t), Coord.key_ofKey (α := $t), Coord.eq_iff (α := $t)] at *; omega))

/-- A point with coordinates in `α`. -/
structure GPoint (α : Type) where
  /-- Horizontal coordinate (grows rightwards). -/
  x : α
  /-- Vertical coordinate (grows downwards). -/
  y : α
  deriving DecidableEq, Repr, Inhabited

/-- A size (width, height) in `α`. -/
structure GSize (α : Type) where
  /-- Width. -/
  w : α
  /-- Height. -/
  h : α
  deriving DecidableEq, Repr, Inhabited

/-- A half-open rectangle `[x0, x1) × [y0, y1)` given by its corners. -/
structure GRect (α : Type) where
  /-- Left edge (inclusive). -/
  x0 : α
  /-- Top edge (inclusive). -/
  y0 : α
  /-- Right edge (exclusive). -/
  x1 : α
  /-- Bottom edge (exclusive). -/
  y1 : α
  deriving DecidableEq, Repr, Inhabited

/-- Insets (padding, borders, safe areas) on the four sides. -/
structure GInsets (α : Type) where
  /-- Top inset. -/
  top : α
  /-- Right inset. -/
  right : α
  /-- Bottom inset. -/
  bottom : α
  /-- Left inset. -/
  left : α
  deriving DecidableEq, Repr, Inhabited

/-- A logical point (`Len` coordinates). -/
abbrev Point := GPoint Len
/-- A logical size. -/
abbrev Size := GSize Len
/-- A logical rectangle. -/
abbrev Rect := GRect Len
/-- Logical insets. -/
abbrev Insets := GInsets Len
/-- A device point (`Int` coordinates). -/
abbrev IPoint := GPoint Int
/-- A device size. -/
abbrev ISize := GSize Int
/-- A device (pixel) rectangle, half-open. -/
abbrev IRect := GRect Int
/-- Device insets. -/
abbrev IInsets := GInsets Int

section Defs

variable {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]

/-- Translation of a point. -/
instance : Add (GPoint α) := ⟨fun p q => ⟨p.x + q.x, p.y + q.y⟩⟩
/-- Difference of two points. -/
instance : Sub (GPoint α) := ⟨fun p q => ⟨p.x - q.x, p.y - q.y⟩⟩

/-- `x` of a sum. -/
@[simp] theorem GPoint.add_x (p q : GPoint α) : (p + q).x = p.x + q.x := rfl
/-- `y` of a sum. -/
@[simp] theorem GPoint.add_y (p q : GPoint α) : (p + q).y = p.y + q.y := rfl
/-- `x` of a difference. -/
@[simp] theorem GPoint.sub_x (p q : GPoint α) : (p - q).x = p.x - q.x := rfl
/-- `y` of a difference. -/
@[simp] theorem GPoint.sub_y (p q : GPoint α) : (p - q).y = p.y - q.y := rfl

/-- All-zero insets. -/
def GInsets.zero : GInsets α := ⟨0, 0, 0, 0⟩

/-- The same inset `d` on every side. -/
def GInsets.uniform (d : α) : GInsets α := ⟨d, d, d, d⟩

/-- Insets are non-negative on every side (L-11). -/
def GInsets.Nonneg (i : GInsets α) : Prop := 0 ≤ i.top ∧ 0 ≤ i.right ∧ 0 ≤ i.bottom ∧ 0 ≤ i.left

namespace GRect

/-- The rectangle with origin `o` and size `s` (no normalisation). -/
def ofOriginSize (o : GPoint α) (s : GSize α) : GRect α := ⟨o.x, o.y, o.x + s.w, o.y + s.h⟩

/-- The top-left corner. -/
def origin (r : GRect α) : GPoint α := ⟨r.x0, r.y0⟩

/-- Width (`x1 - x0`; negative for an inverted rectangle). -/
def width (r : GRect α) : α := r.x1 - r.x0

/-- Height (`y1 - y0`). -/
def height (r : GRect α) : α := r.y1 - r.y0

/-- The size of a rectangle. -/
def size (r : GRect α) : GSize α := ⟨r.width, r.height⟩

/-- Half-open membership: `x0 ≤ p.x < x1` and `y0 ≤ p.y < y1`. -/
def contains (r : GRect α) (p : GPoint α) : Prop :=
  r.x0 ≤ p.x ∧ p.x < r.x1 ∧ r.y0 ≤ p.y ∧ p.y < r.y1

instance (r : GRect α) (p : GPoint α) : Decidable (r.contains p) := by
  unfold contains; infer_instance

/-- A rectangle is empty when it has no width or no height. -/
def IsEmpty (r : GRect α) : Prop := r.x1 ≤ r.x0 ∨ r.y1 ≤ r.y0

instance (r : GRect α) : Decidable r.IsEmpty := by unfold IsEmpty; infer_instance

/-- The normal form of every empty rectangle: all corners `0`. -/
def empty : GRect α := ⟨0, 0, 0, 0⟩

/-- The normal form of a rectangle: `empty` if it is empty, itself otherwise. -/
def normalize (r : GRect α) : GRect α := if r.IsEmpty then empty else r

/-- A rectangle is in normal form: non-empty, or equal to `empty`. -/
def IsNormal (r : GRect α) : Prop := r.IsEmpty → r = empty

/-- Corner-wise intersection, not normalised. -/
def interRaw (a b : GRect α) : GRect α :=
  ⟨max a.x0 b.x0, max a.y0 b.y0, min a.x1 b.x1, min a.y1 b.y1⟩

/-- Intersection, in normal form. -/
def inter (a b : GRect α) : GRect α := normalize (interRaw a b)

/-- The bounding hull of two non-empty rectangles, not normalised. -/
def hullRaw (a b : GRect α) : GRect α :=
  ⟨min a.x0 b.x0, min a.y0 b.y0, max a.x1 b.x1, max a.y1 b.y1⟩

/-- The bounding hull: the smallest rectangle containing both; an empty operand is ignored.
In normal form. -/
def hull (a b : GRect α) : GRect α :=
  if a.IsEmpty then normalize b else if b.IsEmpty then a else hullRaw a b

/-- `a ⊆ b`: every point of `a` lies in `b`. -/
def Subset (a b : GRect α) : Prop := ∀ p, a.contains p → b.contains p

instance : Inter (GRect α) := ⟨inter⟩
/-- `a ∪ b` on rectangles is the bounding hull. -/
instance : Union (GRect α) := ⟨hull⟩
instance : HasSubset (GRect α) := ⟨Subset⟩

/-- Moves a rectangle by `d` (no normalisation). -/
def translate (r : GRect α) (d : GPoint α) : GRect α := ⟨r.x0 + d.x, r.y0 + d.y, r.x1 + d.x, r.y1 + d.y⟩

/-- Shrinks a rectangle by insets (the content box of a border box; no normalisation, so
insets larger than the rectangle give an empty rectangle). -/
def inset (r : GRect α) (i : GInsets α) : GRect α :=
  ⟨r.x0 + i.left, r.y0 + i.top, r.x1 - i.right, r.y1 - i.bottom⟩

end GRect

end Defs

namespace GRect

variable {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]

/-- Two rectangles are equal when their corners have the same keys. -/
theorem ext_key {a b : GRect α} (h0 : Coord.key a.x0 = Coord.key b.x0)
    (h1 : Coord.key a.y0 = Coord.key b.y0) (h2 : Coord.key a.x1 = Coord.key b.x1)
    (h3 : Coord.key a.y1 = Coord.key b.y1) : a = b := by
  cases a; cases b
  simp only at h0 h1 h2 h3
  rw [Coord.key_inj _ _ h0, Coord.key_inj _ _ h1, Coord.key_inj _ _ h2, Coord.key_inj _ _ h3]

/-- `∩` unfolds to `inter`. -/
theorem inter_def (a b : GRect α) : a ∩ b = inter a b := rfl
/-- `∪` unfolds to `hull`. -/
theorem union_def (a b : GRect α) : a ∪ b = hull a b := rfl
/-- `⊆` unfolds to `Subset`. -/
theorem subset_def (a b : GRect α) : a ⊆ b ↔ ∀ p, a.contains p → b.contains p := Iff.rfl

/-- The empty rectangle contains nothing. -/
theorem not_contains_empty (p : GPoint α) : ¬ (empty : GRect α).contains p := by
  simp only [contains, empty]; coord_omega α

/-- `empty` is empty. -/
theorem empty_isEmpty : (empty : GRect α).IsEmpty := by
  simp only [IsEmpty, empty]; coord_omega α

/-- A rectangle is empty exactly when it contains no point. -/
theorem isEmpty_iff (r : GRect α) : r.IsEmpty ↔ ∀ p, ¬ r.contains p := by
  constructor
  · intro h p; simp only [IsEmpty, contains] at *; coord_omega α
  · intro h
    have := h ⟨r.x0, r.y0⟩
    simp only [IsEmpty, contains] at *; coord_omega α

/-- Normalisation keeps the points. -/
theorem contains_normalize (r : GRect α) (p : GPoint α) : r.normalize.contains p ↔ r.contains p := by
  unfold normalize
  by_cases h : r.IsEmpty
  · simp only [h, ite_true]
    exact ⟨fun hp => absurd hp (not_contains_empty p), fun hp => absurd hp ((isEmpty_iff r).mp h p)⟩
  · simp only [h, ite_false]

/-- Every empty rectangle normalises to `empty`. -/
theorem normalize_of_isEmpty {r : GRect α} (h : r.IsEmpty) : r.normalize = empty := by
  simp only [normalize, h, ite_true]

/-- A non-empty rectangle is its own normal form. -/
theorem normalize_of_not_isEmpty {r : GRect α} (h : ¬ r.IsEmpty) : r.normalize = r := by
  simp only [normalize, h, ite_false]

/-- `normalize` returns a rectangle in normal form. -/
theorem normalize_isNormal (r : GRect α) : r.normalize.IsNormal := by
  unfold normalize
  by_cases h : r.IsEmpty
  · simp only [h, ite_true]; intro _; rfl
  · simp only [h, ite_false]; intro h'; exact absurd h' h

/-- A rectangle in normal form is its own normal form. -/
theorem normalize_of_isNormal {r : GRect α} (h : r.IsNormal) : r.normalize = r := by
  by_cases he : r.IsEmpty
  · rw [normalize_of_isEmpty he, h he]
  · exact normalize_of_not_isEmpty he

/-- Rectangles in normal form are equal exactly when they contain the same points: the
normal form is unique (G-1). -/
theorem eq_of_contains_iff {a b : GRect α} (ha : a.IsNormal) (hb : b.IsNormal)
    (h : ∀ p, a.contains p ↔ b.contains p) : a = b := by
  by_cases hae : a.IsEmpty
  · have hbe : b.IsEmpty := (isEmpty_iff b).mpr fun p hp => (isEmpty_iff a).mp hae p ((h p).mpr hp)
    rw [ha hae, hb hbe]
  · have hbe : ¬ b.IsEmpty := fun hbe =>
      hae ((isEmpty_iff a).mpr fun p hp => (isEmpty_iff b).mp hbe p ((h p).mp hp))
    have h1 := (h ⟨a.x0, a.y0⟩).mp
    have h2 := (h ⟨b.x0, b.y0⟩).mpr
    simp only [IsEmpty, contains] at hae hbe h1 h2
    have e0 : Coord.key a.x0 = Coord.key b.x0 := by coord_omega α
    have e1 : Coord.key a.y0 = Coord.key b.y0 := by coord_omega α
    have h3 := h ⟨a.x1, a.y0⟩
    have h4 := h ⟨b.x1, b.y0⟩
    have h5 := h ⟨a.x0, a.y1⟩
    have h6 := h ⟨a.x0, b.y1⟩
    simp only [contains] at h3 h4 h5 h6
    apply ext_key e0 e1
    · coord_omega α
    · coord_omega α

/-- Membership in an intersection (G-1). -/
theorem contains_inter (a b : GRect α) (p : GPoint α) :
    (a ∩ b).contains p ↔ a.contains p ∧ b.contains p := by
  rw [inter_def, inter, contains_normalize]
  simp only [interRaw, contains]; coord_omega α

/-- An intersection is in normal form. -/
theorem inter_isNormal (a b : GRect α) : (a ∩ b).IsNormal := normalize_isNormal _

/-- `∩` is commutative (G-1). -/
theorem inter_comm (a b : GRect α) : a ∩ b = b ∩ a :=
  eq_of_contains_iff (inter_isNormal a b) (inter_isNormal b a) fun p => by
    rw [contains_inter, contains_inter]; exact And.comm

/-- `∩` is associative (G-1). -/
theorem inter_assoc (a b c : GRect α) : a ∩ b ∩ c = a ∩ (b ∩ c) :=
  eq_of_contains_iff (inter_isNormal _ _) (inter_isNormal _ _) fun p => by
    simp only [contains_inter]; exact and_assoc

/-- `a ∩ a` is the normal form of `a` (G-1). -/
theorem inter_self (a : GRect α) : a ∩ a = a.normalize :=
  eq_of_contains_iff (inter_isNormal a a) (normalize_isNormal a) fun p => by
    rw [contains_inter, contains_normalize]; exact and_self_iff

/-- `∩` is idempotent on rectangles in normal form (G-1). -/
theorem inter_self_of_isNormal {a : GRect α} (h : a.IsNormal) : a ∩ a = a := by
  rw [inter_self, normalize_of_isNormal h]

/-- The intersection of two rectangles with no common point is `empty`. -/
theorem inter_eq_empty {a b : GRect α} (h : ∀ p, ¬ (a.contains p ∧ b.contains p)) :
    a ∩ b = empty :=
  eq_of_contains_iff (inter_isNormal a b) (fun _ => rfl) fun p => by
    rw [contains_inter]; exact ⟨fun hp => absurd hp (h p), fun hp => absurd hp (not_contains_empty p)⟩

/-- The hull is in normal form. -/
theorem hull_isNormal (a b : GRect α) : (a ∪ b).IsNormal := by
  rw [union_def]; unfold hull
  by_cases ha : a.IsEmpty
  · simp only [ha, ite_true]; exact normalize_isNormal b
  · by_cases hb : b.IsEmpty
    · simp only [ha, hb, ite_true, ite_false]; intro h; exact absurd h ha
    · simp only [ha, hb, ite_false]
      intro h; simp only [IsEmpty, hullRaw] at ha hb h; exfalso; coord_omega α

/-- `a ⊆ a ∪ b`: the hull contains the left operand (G-1). -/
theorem subset_hull_left (a b : GRect α) : a ⊆ a ∪ b := by
  intro p hp
  rw [union_def]; unfold hull
  by_cases ha : a.IsEmpty
  · exact absurd hp ((isEmpty_iff a).mp ha p)
  · by_cases hb : b.IsEmpty
    · simp only [ha, hb, ite_true, ite_false]; exact hp
    · simp only [ha, hb, ite_false]
      simp only [hullRaw, contains] at hp ⊢; coord_omega α

/-- `b ⊆ a ∪ b`: the hull contains the right operand (G-1). -/
theorem subset_hull_right (a b : GRect α) : b ⊆ a ∪ b := by
  intro p hp
  rw [union_def]; unfold hull
  by_cases hb : b.IsEmpty
  · exact absurd hp ((isEmpty_iff b).mp hb p)
  · by_cases ha : a.IsEmpty
    · simp only [ha, ite_true]; exact (contains_normalize b p).mpr hp
    · simp only [ha, hb, ite_false]
      simp only [hullRaw, contains] at hp ⊢; coord_omega α

/-- The hull is the smallest rectangle containing both operands: a non-empty rectangle `c`
containing `a` and `b` contains `a ∪ b`. -/
theorem hull_subset {a b c : GRect α} (ha : a ⊆ c) (hb : b ⊆ c) : a ∪ b ⊆ c := by
  intro p hp
  rw [union_def] at hp; unfold hull at hp
  by_cases hae : a.IsEmpty
  · simp only [hae, ite_true] at hp; exact hb p ((contains_normalize b p).mp hp)
  · by_cases hbe : b.IsEmpty
    · simp only [hae, hbe, ite_true, ite_false] at hp; exact ha p hp
    · simp only [hae, hbe, ite_false] at hp
      have h1 := ha ⟨a.x0, a.y0⟩
      have h2 := ha ⟨Coord.ofKey (Coord.key a.x1 - 1), Coord.ofKey (Coord.key a.y1 - 1)⟩
      have h3 := hb ⟨b.x0, b.y0⟩
      have h4 := hb ⟨Coord.ofKey (Coord.key b.x1 - 1), Coord.ofKey (Coord.key b.y1 - 1)⟩
      simp only [IsEmpty, contains, hullRaw] at hae hbe hp h1 h2 h3 h4 ⊢
      coord_omega α

/-- Moving a rectangle and a point by the same offset keeps membership. -/
theorem contains_translate (r : GRect α) (d p : GPoint α) :
    (r.translate d).contains (p + d) ↔ r.contains p := by
  simp only [translate, contains, GPoint.add_x, GPoint.add_y]; coord_omega α

/-- Membership in a moved rectangle: `p` lies in `r` moved by `d` iff `p - d` lies in `r`. -/
theorem contains_translate_iff (r : GRect α) (d p : GPoint α) :
    (r.translate d).contains p ↔ r.contains (p - d) := by
  simp only [translate, contains, GPoint.sub_x, GPoint.sub_y]; coord_omega α

/-- Translation keeps emptiness. -/
theorem isEmpty_translate (r : GRect α) (d : GPoint α) : (r.translate d).IsEmpty ↔ r.IsEmpty := by
  simp only [translate, IsEmpty]; coord_omega α

/-- With non-negative insets the content box lies inside the rectangle (L-11). -/
theorem inset_subset (r : GRect α) {i : GInsets α} (h : i.Nonneg) : r.inset i ⊆ r := by
  intro p hp
  simp only [inset, contains, GInsets.Nonneg] at hp h ⊢; coord_omega α

/-- Membership in an inset rectangle. -/
theorem contains_inset (r : GRect α) (i : GInsets α) (p : GPoint α) :
    (r.inset i).contains p ↔
      r.x0 + i.left ≤ p.x ∧ p.x < r.x1 - i.right ∧ r.y0 + i.top ≤ p.y ∧ p.y < r.y1 - i.bottom :=
  Iff.rfl

end GRect

end LeanGtk
