import LeanGtk.Layout.Constraints

/-!
# Layout output (Plan.md §4.5 L-1, L-2, L-14, §5.4)

Each origin is relative to the parent. Containment is checked against its local rectangle.
Clipping and overflow diagnostics remain distinct, so a clipped overrun is still observable.
-/

namespace LeanGtk

/-- A child and the origin assigned to it by its parent. -/
structure Placed (α : Type) where
  /-- Top left corner of the child, relative to that of the parent. -/
  origin : Point
  /-- The child. -/
  box : α
  deriving Inhabited

/-- A laid-out subtree, with an optional distance from the top edge to the baseline,
children in layout order, and separate overflow and clipping flags. -/
structure Box where
  /-- Width and height in logical pixels. -/
  size : Size
  /-- Distance from the top edge to the baseline of the text. `none` if there is no text line to
  align with. -/
  baseline : Option Len := none
  /-- The placed children, in layout order. -/
  children : Array (Placed Box) := #[]
  /-- The content does not fit into the size. This is a diagnostic and does not cut anything. -/
  overflow : Bool := false
  /-- Cut the children to this box, for painting and for pointer input. -/
  clip : Bool := false
  /-- Preserved viewport position when an animated first child moves
  independently of its allocated slot. Ordinary boxes infer it from placement. -/
  scrollPosition : Option Len := none

namespace Box

/-- Actual logical width. -/
def w (b : Box) : Len := b.size.w

/-- Actual logical height. -/
def h (b : Box) : Len := b.size.h

/-- Local bounds, starting at the box origin. -/
def bounds (b : Box) : Rect := ⟨0,0,b.w,b.h⟩

end Box

namespace Placed

/-- Position and extent of the child, in parent coordinates. -/
def frame (p : Placed Box) : Rect := .ofOriginSize p.origin p.box.size

/-- Fit within a content rectangle. Empty children have no occupied pixels. -/
def Fits (p : Placed Box) (r : Rect) : Prop :=
  p.frame.IsEmpty ∨
    (r.x0 ≤ p.frame.x0 ∧ p.frame.x1 ≤ r.x1 ∧ r.y0 ≤ p.frame.y0 ∧ p.frame.y1 ≤ r.y1)

instance (p : Placed Box) (r : Rect) : Decidable (p.Fits r) := by
  unfold Fits; infer_instance

/-- The executable fit test implies geometric containment. -/
theorem Fits.subset {p : Placed Box} {r : Rect} (h : p.Fits r) : p.frame ⊆ r := by
  intro q hq
  unfold Fits GRect.IsEmpty at h
  unfold GRect.contains at hq ⊢
  coord_omega Len

end Placed

namespace Box

/-- Index of the first child that exceeds the content rectangle, for diagnostics. -/
def firstOverflow (b : Box) : Option Nat :=
  b.children.findIdx? (fun p => !(decide (p.Fits b.bounds)))

/-- Check every child in order for containment within the local bounds. -/
def childrenFit (b : Box) : Bool := b.children.all (fun p => decide (p.Fits b.bounds))

/-- Apply a parent's constraints and clamp the baseline to the new height. Keep explicit
overflow information and mark any newly overflowing child. Positions are preserved. -/
def constrain (b : Box) (c : Constraints) : Box :=
  let size := c.constrain b.size
  let out := { b with size, baseline := b.baseline.map (fun y => min size.h (max 0 y)) }
  { out with overflow := b.overflow || !out.childrenFit }

/-- A leaf with no children. -/
def leaf (c : Constraints) (preferred : Size) (baseline : Option Len := none) : Box :=
  constrain { size := preferred, baseline } c

/-- Applying constraints always enforces L-1, even on a negative proposal. -/
theorem constrain_fits (b : Box) (c : Constraints) : c.Fits (b.constrain c).size :=
  c.constrain_fits _

/-- Applying constraints does not modify the positions, order or contents of children. -/
@[simp] theorem constrain_children (b : Box) (c : Constraints) :
    (b.constrain c).children = b.children := rfl

/-- An accepted baseline lies between the top and bottom edges of the box. -/
theorem constrain_baseline (b : Box) (c : Constraints) (y : Len)
    (h : (b.constrain c).baseline = some y) : 0 ≤ y ∧ y ≤ (b.constrain c).h := by
  have hn := (c.constrain_fits b.size).nonneg.2
  simp only [constrain, Box.h] at h ⊢
  cases hb : b.baseline <;> simp [hb] at h
  subst y
  coord_omega Len

/-- After constraining, either overflow is reported or each child's frame is contained
within the parent's local bounds (L-2). -/
theorem constrain_inside (b : Box) (c : Constraints) (p : Placed Box)
    (hp : p ∈ (b.constrain c).children) :
    (b.constrain c).overflow = true ∨ p.frame ⊆ (b.constrain c).bounds := by
  by_cases ho : (b.constrain c).overflow = true
  · exact Or.inl ho
  right
  apply Placed.Fits.subset
  have hh : (b.constrain c).childrenFit = true := by
    simp only [constrain, Bool.or_eq_true, Bool.not_eq_true, not_or] at ho
    exact (show ∀ x : Bool, (!x) = false → x = true by decide) _ ho.2
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hp
  simp only [childrenFit, Array.all_eq_true, decide_eq_true_eq] at hh
  exact hh i hi

end Box
end LeanGtk
