import LeanGtk.Core.Geom

/-!
# Regions: finite unions of rectangles (Plan.md §4.2 G-1)

A region is a finite union of half-open rectangles. The reference representation is a plain
list (`GRegion.rects`); the rectangles may overlap and may be empty. A point lies in a region
when it lies in one of its rectangles.

* `r ∪ s`: the two lists appended.
* `r ∩ s`: every pairwise intersection (empty ones dropped).
* `r \ s`: each rectangle of `s` is cut out of every piece of `r` in turn; a rectangle minus a
  rectangle (`GRect.sub`) is at most four rectangles (the bands above and below the cut, and
  the parts left and right of it).

They satisfy the membership laws of G-1 (`contains_union`, `contains_inter`,
`contains_diff`). `Region` has `Len` coordinates, `IRegion` device `Int` coordinates (damage
and culling). All functions are structural folds over lists.
-/

set_option linter.unusedSectionVars false

namespace LeanGtk

/-- A finite union of rectangles with coordinates in `α`. -/
structure GRegion (α : Type) where
  /-- The rectangles; they may overlap and may be empty. -/
  rects : List (GRect α)
  deriving DecidableEq, Repr, Inhabited

/-- A logical region (`Len` coordinates). -/
abbrev Region := GRegion Len
/-- A device region (`Int` coordinates). -/
abbrev IRegion := GRegion Int

section Defs

variable {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]

namespace GRect

/-- `a` minus `b` as at most four rectangles, none of them empty: the band of `a` above `b`,
the band below `b`, and the parts of `a` left and right of `b` between those bands. If the two
do not meet, the result is `[a]` (or `[]` when `a` is empty). -/
def sub (a b : GRect α) : List (GRect α) :=
  if (interRaw a b).IsEmpty then
    [a].filter fun r => !decide r.IsEmpty
  else
    let y0 := max a.y0 b.y0
    let y1 := min a.y1 b.y1
    [⟨a.x0, a.y0, a.x1, y0⟩, ⟨a.x0, y1, a.x1, a.y1⟩,
      ⟨a.x0, y0, max a.x0 b.x0, y1⟩, ⟨min a.x1 b.x1, y0, a.x1, y1⟩].filter
      fun r => !decide r.IsEmpty

end GRect

namespace GRegion

/-- The empty region. -/
def empty : GRegion α := ⟨[]⟩

/-- The region of one rectangle. -/
def ofRect (r : GRect α) : GRegion α := ⟨[r]⟩

/-- `p` lies in one of the region's rectangles. -/
def contains (g : GRegion α) (p : GPoint α) : Prop := ∃ r, r ∈ g.rects ∧ r.contains p

instance (g : GRegion α) (p : GPoint α) : Decidable (g.contains p) := by
  unfold contains; infer_instance

/-- Union: the rectangles of both regions. -/
def union (g h : GRegion α) : GRegion α := ⟨g.rects ++ h.rects⟩

/-- Intersection: every non-empty pairwise intersection. -/
def inter (g h : GRegion α) : GRegion α :=
  ⟨g.rects.flatMap fun a => (h.rects.map fun b => a ∩ b).filter fun r => !decide r.IsEmpty⟩

/-- Cuts one rectangle out of a list of pieces. -/
def cut (pieces : List (GRect α)) (b : GRect α) : List (GRect α) :=
  pieces.flatMap fun a => a.sub b

/-- Difference: every rectangle of `h` cut out of the non-empty rectangles of `g`, one after
the other. Every rectangle of the result is non-empty. -/
def diff (g h : GRegion α) : GRegion α :=
  ⟨h.rects.foldl cut (g.rects.filter fun r => !decide r.IsEmpty)⟩

/-- The bounding hull of a region (`GRect.empty` for a region with no point). -/
def bounds (g : GRegion α) : GRect α := g.rects.foldl GRect.hull GRect.empty

/-- The region has no point (every rectangle is empty). -/
def isEmpty (g : GRegion α) : Bool := g.rects.all fun r => decide r.IsEmpty

/-- Moves every rectangle of the region by `d`. -/
def translate (g : GRegion α) (d : GPoint α) : GRegion α := ⟨g.rects.map (·.translate d)⟩

instance : Union (GRegion α) := ⟨union⟩
instance : Inter (GRegion α) := ⟨inter⟩
instance : SDiff (GRegion α) := ⟨diff⟩

end GRegion

end Defs

variable {α : Type} [LE α] [LT α] [Min α] [Max α] [Add α] [Sub α] [Zero α] [Coord α]

namespace GRect

/-- Dropping empty rectangles from a list keeps its points. -/
theorem exists_filter_nonempty (l : List (GRect α)) (p : GPoint α) :
    (∃ r, r ∈ l.filter (fun r => !decide r.IsEmpty) ∧ r.contains p) ↔ ∃ r, r ∈ l ∧ r.contains p := by
  constructor
  · rintro ⟨r, hr, hp⟩; exact ⟨r, (List.mem_filter.mp hr).1, hp⟩
  · rintro ⟨r, hr, hp⟩
    refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hp⟩
    have : ¬ r.IsEmpty := fun he => (isEmpty_iff r).mp he p hp
    simp only [this, decide_false, Bool.not_false]

/-- Membership in a rectangle minus a rectangle. -/
theorem contains_sub (a b : GRect α) (p : GPoint α) :
    (∃ r, r ∈ a.sub b ∧ r.contains p) ↔ a.contains p ∧ ¬ b.contains p := by
  unfold sub
  by_cases h : (interRaw a b).IsEmpty
  · simp only [h, ite_true, exists_filter_nonempty, List.mem_singleton, exists_eq_left]
    simp only [IsEmpty, interRaw, contains] at h ⊢
    coord_omega α
  · simp only [h, ite_false, exists_filter_nonempty, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]
    simp only [IsEmpty, interRaw, contains] at h ⊢
    coord_omega α

end GRect

namespace GRegion

/-- `∪` unfolds to `union`. -/
theorem union_def (g h : GRegion α) : g ∪ h = union g h := rfl
/-- `∩` unfolds to `inter`. -/
theorem inter_def (g h : GRegion α) : g ∩ h = inter g h := rfl
/-- `\` unfolds to `diff`. -/
theorem sdiff_def (g h : GRegion α) : g \ h = diff g h := rfl

/-- The empty region contains nothing. -/
theorem not_contains_empty (p : GPoint α) : ¬ (empty : GRegion α).contains p := by
  simp [contains, empty]

/-- Membership in the region of one rectangle. -/
theorem contains_ofRect (r : GRect α) (p : GPoint α) : (ofRect r).contains p ↔ r.contains p := by
  simp [contains, ofRect]

/-- Membership in a union (G-1). -/
theorem contains_union (g h : GRegion α) (p : GPoint α) :
    (g ∪ h).contains p ↔ g.contains p ∨ h.contains p := by
  simp only [union_def, union, contains, List.mem_append]
  constructor
  · rintro ⟨r, hr | hr, hp⟩
    · exact Or.inl ⟨r, hr, hp⟩
    · exact Or.inr ⟨r, hr, hp⟩
  · rintro (⟨r, hr, hp⟩ | ⟨r, hr, hp⟩)
    · exact ⟨r, Or.inl hr, hp⟩
    · exact ⟨r, Or.inr hr, hp⟩

/-- Membership in an intersection (G-1). -/
theorem contains_inter (g h : GRegion α) (p : GPoint α) :
    (g ∩ h).contains p ↔ g.contains p ∧ h.contains p := by
  simp only [inter_def, inter, contains]
  constructor
  · rintro ⟨r, hr, hp⟩
    obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨hc, -⟩ := List.mem_filter.mp hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have := (GRect.contains_inter a b p).mp hp
    exact ⟨⟨a, ha, this.1⟩, ⟨b, hb, this.2⟩⟩
  · rintro ⟨⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩
    have hab : (a ∩ b).contains p := (GRect.contains_inter a b p).mpr ⟨hpa, hpb⟩
    obtain ⟨r, hr, hp⟩ := (GRect.exists_filter_nonempty (h.rects.map fun b => a ∩ b) p).mpr
      ⟨a ∩ b, List.mem_map.mpr ⟨b, hb, rfl⟩, hab⟩
    exact ⟨r, List.mem_flatMap.mpr ⟨a, ha, hr⟩, hp⟩

/-- Membership after cutting one rectangle out of a list of pieces. -/
theorem contains_cut (pieces : List (GRect α)) (b : GRect α) (p : GPoint α) :
    (∃ r, r ∈ cut pieces b ∧ r.contains p) ↔ (∃ r, r ∈ pieces ∧ r.contains p) ∧ ¬ b.contains p := by
  simp only [cut]
  constructor
  · rintro ⟨r, hr, hp⟩
    obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp hr
    have := (GRect.contains_sub a b p).mp ⟨r, hr, hp⟩
    exact ⟨⟨a, ha, this.1⟩, this.2⟩
  · rintro ⟨⟨a, ha, hpa⟩, hb⟩
    obtain ⟨r, hr, hp⟩ := (GRect.contains_sub a b p).mpr ⟨hpa, hb⟩
    exact ⟨r, List.mem_flatMap.mpr ⟨a, ha, hr⟩, hp⟩

/-- Membership after cutting a list of rectangles out of a list of pieces. -/
theorem contains_foldl_cut (bs pieces : List (GRect α)) (p : GPoint α) :
    (∃ r, r ∈ bs.foldl cut pieces ∧ r.contains p) ↔
      (∃ r, r ∈ pieces ∧ r.contains p) ∧ ¬ ∃ b, b ∈ bs ∧ b.contains p := by
  induction bs generalizing pieces with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih, contains_cut]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun h => h.elim h2 h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩

/-- Membership in a difference (G-1). -/
theorem contains_diff (g h : GRegion α) (p : GPoint α) :
    (g \ h).contains p ↔ g.contains p ∧ ¬ h.contains p := by
  simp only [sdiff_def, diff, contains]
  rw [contains_foldl_cut, GRect.exists_filter_nonempty]

/-- Every point of a region lies in its bounds. -/
theorem contains_bounds (g : GRegion α) (p : GPoint α) (h : g.contains p) : g.bounds.contains p := by
  obtain ⟨r, hr, hp⟩ := h
  unfold bounds
  suffices ∀ (l : List (GRect α)) (acc : GRect α),
      (acc.contains p ∨ ∃ r, r ∈ l ∧ r.contains p) → (l.foldl GRect.hull acc).contains p from
    this g.rects _ (Or.inr ⟨r, hr, hp⟩)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | ⟨_, h, _⟩
    · exact h
    · simp at h
  | cons c l ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    rcases h with h | ⟨r, hr, hp⟩
    · exact Or.inl (GRect.subset_hull_left acc c p h)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl (GRect.subset_hull_right acc r p hp)
      · exact Or.inr ⟨r, hr, hp⟩

/-- `isEmpty` decides that a region has no point. -/
theorem isEmpty_iff (g : GRegion α) : g.isEmpty = true ↔ ∀ p, ¬ g.contains p := by
  simp only [isEmpty, List.all_eq_true, decide_eq_true_eq, contains]
  constructor
  · rintro h p ⟨r, hr, hp⟩; exact (GRect.isEmpty_iff r).mp (h r hr) p hp
  · intro h r hr; exact (GRect.isEmpty_iff r).mpr fun p hp => h p ⟨r, hr, hp⟩

/-- Moving a region and a point by the same offset keeps membership. -/
theorem contains_translate (g : GRegion α) (d p : GPoint α) :
    (g.translate d).contains (p + d) ↔ g.contains p := by
  simp only [translate, contains, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hp⟩; exact ⟨r, hr, (GRect.contains_translate r d p).mp hp⟩
  · rintro ⟨r, hr, hp⟩; exact ⟨_, ⟨r, hr, rfl⟩, (GRect.contains_translate r d p).mpr hp⟩

end GRegion

end LeanGtk
