import LeanGtk.Layout.Box

/-!
# Scroll geometry (Plan.md §4.5 L-10, §5.4)

Each axis scrolls independently. A resize keeps the old offset where possible and
otherwise clamps it. Thumb positions measure the distance of the thumb's leading
edge from the start of the track. Scaling floors to 1/64 px after multiplication,
so both ends of a nondegenerate range are exact. A stationary thumb maps to zero.
-/

namespace LeanGtk.Scroll

/-- Content and viewport lengths on a single axis. -/
structure Axis where
  content : Len
  viewport : Len
  deriving Repr, DecidableEq, Inhabited

namespace Axis

/-- Horizontal geometry of a content box and its viewport. -/
def horizontal (content viewport : Size) : Axis := ⟨content.w,viewport.w⟩

/-- Vertical geometry of a content box and its viewport. -/
def vertical (content viewport : Size) : Axis := ⟨content.h,viewport.h⟩

/-- The offset that aligns the far edges, or zero if everything fits. -/
def maxOffset (a : Axis) : Len := max 0 (a.content - a.viewport)

/-- Clip a requested offset into the visible range. -/
def clamp (a : Axis) (x : Len) : Len := min a.maxOffset (max 0 x)

/-- The scroll range always contains zero. -/
theorem nonneg (a : Axis) : 0 ≤ a.maxOffset := by unfold maxOffset; coord_omega Len

/-- Every requested offset produces a legal offset. -/
theorem clamp_bounds (a : Axis) (x : Len) : 0 ≤ a.clamp x ∧ a.clamp x ≤ a.maxOffset := by
  have := a.nonneg
  unfold clamp
  coord_omega Len

/-- Legal offsets are fixed points. -/
theorem clamp_eq (a : Axis) (x : Len) (h : 0 ≤ x ∧ x ≤ a.maxOffset) : a.clamp x = x := by
  unfold clamp
  coord_omega Len

/-- Increasing the requested offset never decreases the actual offset. -/
theorem clamp_mono (a : Axis) {x y : Len} (h : x ≤ y) : a.clamp x ≤ a.clamp y := by
  unfold clamp
  coord_omega Len

end Axis

/-- One axis of persistent view state, valid for its current geometry. -/
structure State where
  axis : Axis
  offset : Len
  valid : 0 ≤ offset ∧ offset ≤ axis.maxOffset
  deriving Repr, DecidableEq

/-- Set an absolute scroll position. -/
def Axis.atOffset (a : Axis) (x : Len) : State := ⟨a,a.clamp x,a.clamp_bounds x⟩

/-- Scroll relative to the current offset. -/
def State.move (s : State) (delta : Len) : State := s.axis.atOffset (s.offset + delta)

/-- Update either or both extents, preserving the old offset up to the new end. -/
def State.resize (s : State) (a : Axis) : State := a.atOffset s.offset

/-- Map the interval from zero to `source` onto zero to `target`, with saturation.
A nonpositive source extent has no travel. -/
def project (source target x : Len) : Len :=
  ⟨(target.units.toNat * min source.units.toNat x.units.toNat / source.units.toNat : Nat)⟩

/-- Saturated projection preserves order. -/
theorem project_mono (s t : Len) {x y : Len} (h : x ≤ y) : project s t x ≤ project s t y := by
  simp only [Len.le_iff, project, Int.ofNat_le] at *
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  omega

/-- Projection cannot leave the target interval. -/
theorem project_bounds (s t x : Len) (ht : 0 ≤ t) : 0 ≤ project s t x ∧ project s t x ≤ t := by
  have h : t.units.toNat * min s.units.toNat x.units.toNat / s.units.toNat ≤ t.units.toNat := by
    by_cases hs : s.units.toNat = 0
    · simp [hs]
    · have hle := Nat.div_le_div_right (c := s.units.toNat)
        (Nat.mul_le_mul_left t.units.toNat (Nat.min_le_left s.units.toNat x.units.toNat))
      rwa [Nat.mul_div_cancel _ (by omega)] at hle
  change 0 ≤ t.units at ht
  have hle := Int.ofNat_le.mpr h
  rw [Int.toNat_of_nonneg ht] at hle
  exact ⟨Int.natCast_nonneg _, hle⟩

/-- At the end of a positive source interval the target endpoint is reached exactly. -/
theorem project_end (s t : Len) (hs : 0 < s) (ht : 0 ≤ t) : project s t s = t := by
  change 0 < s.units at hs
  change 0 ≤ t.units at ht
  unfold project
  rw [Nat.min_self, Nat.mul_div_cancel _ (by omega), Int.toNat_of_nonneg ht]

/-- The scroll bar has a track length and a theme-supplied minimum thumb length.
The default minimum is one logical subpixel. -/
structure Bar where
  axis : Axis
  track : Len
  minThumb : Len := ⟨1⟩
  deriving Repr, DecidableEq, Inhabited

namespace Bar

/-- Effective track length. Negative proposals collapse to zero. -/
def length (b : Bar) : Len := max 0 b.track

/-- A proportional thumb, clamped to the minimum and available track.
When everything fits it fills the track. -/
def thumb (b : Bar) : Len :=
  if b.axis.content ≤ b.axis.viewport then b.length
  else min b.length (max (max 0 b.minThumb) (project b.axis.content b.length b.axis.viewport))

/-- Distance the thumb's leading edge can travel. -/
def travel (b : Bar) : Len := b.length - b.thumb

/-- Map an absolute content offset to the thumb's leading edge. -/
def position (b : Bar) (offset : Len) : Len := project b.axis.maxOffset b.travel offset

/-- Map a thumb drag's leading edge back to a content offset. -/
def offsetAt (b : Bar) (pos : Len) : Len := project b.travel b.axis.maxOffset pos

/-- Thumb length is nonnegative and bounded by the track. -/
theorem thumb_bounds (b : Bar) : 0 ≤ b.thumb ∧ b.thumb ≤ b.length := by
  have : 0 ≤ b.length := by unfold length; coord_omega Len
  unfold thumb
  split <;> coord_omega Len

/-- A thumb has nonnegative travel, including on a track of length zero. -/
theorem travel_nonneg (b : Bar) : 0 ≤ b.travel := by
  have h := b.thumb_bounds.2
  change b.thumb.units ≤ b.length.units at h
  change 0 ≤ b.length.units - b.thumb.units
  omega

/-- The entire thumb, including its trailing edge, fits on the track. -/
theorem position_bounds (b : Bar) (x : Len) :
    0 ≤ b.position x ∧ b.position x + b.thumb ≤ b.length := by
  have h : 0 ≤ b.position x ∧ b.position x ≤ b.length - b.thumb :=
    project_bounds _ _ _ b.travel_nonneg
  coord_omega Len

/-- Every drag produces a legal scroll offset. -/
theorem offsetAt_bounds (b : Bar) (p : Len) :
    0 ≤ b.offsetAt p ∧ b.offsetAt p ≤ b.axis.maxOffset :=
  project_bounds _ _ _ b.axis.nonneg

end Bar
end LeanGtk.Scroll
