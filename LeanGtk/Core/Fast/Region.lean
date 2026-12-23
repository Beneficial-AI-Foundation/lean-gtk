import LeanGtk.Core.Region

/-! # Banded regions (Plan.md §4.2 G-1, §8.4 P-2)

Cut only at vertical endpoints. A horizontal sweep coalesces touching spans,
so repeated point queries need to examine the spans of at most one band.
Coordinates are signed keys in the original units, including for logical lengths.
-/

namespace LeanGtk

namespace FastRegion

/-- A half-open interval on either axis. -/
structure Span where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- One horizontal strip with the same coverage throughout its height. -/
structure Band where
  y : Span
  xs : List Span
  deriving DecidableEq, Repr

/-- Point membership along one axis. -/
def Span.has (s : Span) (x : Int) : Prop := s.lo ≤ x ∧ x < s.hi

instance (s : Span) (x : Int) : Decidable (s.has x) := by unfold Span.has; infer_instance

/-- Nonempty spans with a positive gap between successive spans. -/
def Runs (xs : List Span) : Prop :=
  (∀ s ∈ xs, s.lo < s.hi) ∧ xs.Pairwise (fun a b => a.hi < b.lo)

/-- Insert in decreasing order of right endpoints, extending the first run
to the left when it touches the new interval. -/
def push (s : Span) : List Span → List Span
  | [] => [s]
  | a :: rest =>
    if s.hi < a.lo then s :: a :: rest
    else ⟨min s.lo a.lo,a.hi⟩ :: rest

/-- Merge a row into disjoint runs. -/
def merge (xs : List Span) : List Span :=
  ((xs.filter fun s => decide (s.lo < s.hi)).mergeSort
    (fun a b => decide (a.hi ≤ b.hi))).foldr push []

/-- All successive pairs of sorted endpoints, including zero-height pairs. -/
def strips (edges : List Int) : List Span := edges.zipWith Span.mk edges.tail

/-- Extract both ends of every band. -/
def edges (bs : List Band) : List Int := bs.flatMap fun b => [b.y.lo,b.y.hi]

/-- Gather the runs covering this entire strip. -/
def row (bs : List Band) (y : Span) : List Span :=
  bs.flatMap fun b => if b.y.lo ≤ y.lo ∧ y.hi ≤ b.y.hi then b.xs else []

/-- Emit only positive-height strips with nonempty coverage. -/
def emit (f : Span → List Span) (y : Span) : Option Band :=
  if y.lo < y.hi then
    let xs := merge (f y)
    if xs.isEmpty then none else some ⟨y,xs⟩
  else none

/-- Pairwise intersection within one horizontal strip. -/
def meet (xs zs : List Span) : List Span :=
  xs.flatMap fun a => zs.map fun b => ⟨max a.lo b.lo,min a.hi b.hi⟩

/-- Cut out a run within one horizontal strip, dropping empty fragments. -/
def cut (xs : List Span) (b : Span) : List Span :=
  xs.flatMap fun a =>
    [Span.mk a.lo (min a.hi b.lo),⟨max a.lo b.hi,a.hi⟩].filter fun s => decide (s.lo < s.hi)

end FastRegion

/-- Bands carry the source coordinate type to keep device and logical units separate. -/
structure FastRegion (α : Type) where
  bands : List FastRegion.Band
  deriving DecidableEq, Repr

namespace FastRegion

variable {α : Type}

/-- Ordered disjoint bands with no empty rows or unmerged runs. -/
def Valid (g : FastRegion α) : Prop :=
  (∀ b ∈ g.bands, b.y.lo < b.y.hi ∧ b.xs ≠ [] ∧ Runs b.xs) ∧
    g.bands.Pairwise (fun a b => a.y.hi ≤ b.y.lo)

/-- Apply a horizontal operation on the common refinement of both sets of bands. -/
def sweep (op : List Span → List Span → List Span) (g h : FastRegion α) : FastRegion α :=
  let ys := (edges g.bands ++ edges h.bands).mergeSort (fun a b => decide (a ≤ b))
  ⟨(strips ys).filterMap (emit fun y => op (row g.bands y) (row h.bands y))⟩

/-- Region with no bands. -/
def empty : FastRegion α := ⟨[]⟩

instance : Union (FastRegion α) := ⟨sweep (· ++ ·)⟩
instance : Inter (FastRegion α) := ⟨sweep meet⟩
instance : SDiff (FastRegion α) := ⟨sweep (fun xs zs => zs.foldl cut xs)⟩

/-- Test emptiness of a valid region in constant time. -/
def isEmpty (g : FastRegion α) : Bool := g.bands.isEmpty

variable [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]

/-- Unsorted input, one strip per rectangle. -/
def raw (g : GRegion α) : FastRegion α :=
  ⟨g.rects.map fun r => ⟨⟨Coord.key r.y0,Coord.key r.y1⟩,[⟨Coord.key r.x0,Coord.key r.x1⟩]⟩⟩

/-- Normalize an arbitrary rectangle list. -/
def ofRegion (g : GRegion α) : FastRegion α := raw g ∪ empty

/-- Recover a rectangle list for existing region consumers. -/
def toRegion (g : FastRegion α) : GRegion α :=
  ⟨g.bands.flatMap fun b => b.xs.map fun s =>
    ⟨Coord.ofKey s.lo,Coord.ofKey b.y.lo,Coord.ofKey s.hi,Coord.ofKey b.y.hi⟩⟩

/-- Move every band and run without sorting again. -/
def translate (g : FastRegion α) (d : GPoint α) : FastRegion α :=
  let move (k : Int) (s : Span) : Span := ⟨s.lo + k,s.hi + k⟩
  ⟨g.bands.map fun b => ⟨move (Coord.key d.y) b.y,b.xs.map (move (Coord.key d.x))⟩⟩

/-- Skip bands above the query, then inspect only the first remaining band. -/
def contains (g : FastRegion α) (p : GPoint α) : Bool :=
  match g.bands.find? (fun b => decide (Coord.key p.y < b.y.hi)) with
  | none => false
  | some b => decide (b.y.lo ≤ Coord.key p.y) && b.xs.any fun s => decide (s.has (Coord.key p.x))

end FastRegion
end LeanGtk
