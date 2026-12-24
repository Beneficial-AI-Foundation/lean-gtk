import LeanGtk.Core.Fast.EdgeInt
import LeanGtk.Layout.Protocol

/-!
# Device-pixel layout trees (Plan.md §4.5 L-13, §4.2 G-3)

Accumulate exact logical origins down the tree. Snap absolute edges exactly once,
including both ends of a gap. Rounding widths or parent translations independently
would lose shared edges. Device frames and baselines use absolute coordinates.
-/

namespace LeanGtk

/-- One laid-out subtree in absolute device pixels. -/
structure DeviceBox where
  frame : IRect
  baseline : Option Int
  children : Array DeviceBox
  overflow : Bool
  clip : Bool

/-- Snap a logical rectangle relative to an exact logical origin. -/
def Scale.snapRectAt (s : Scale) (o : Point) (r : Rect) : IRect :=
  ⟨s.edge (o.x + r.x0), s.edge (o.y + r.y0), s.edge (o.x + r.x1), s.edge (o.y + r.y1)⟩

/-- Snap the entire subtree rooted at logical origin `o`, preserving child order,
clipping and overflow information. -/
def Box.snap (b : Box) (s : Scale) (o : Point := ⟨0,0⟩) : DeviceBox :=
  { frame := s.snapRectAt o b.bounds
    baseline := b.baseline.map fun y => s.edge (o.y + y)
    children := b.children.attach.map fun c => c.val.box.snap s (o + c.val.origin)
    overflow := b.overflow
    clip := b.clip }
termination_by sizeOf b
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases b
  rcases c with ⟨⟨p,b⟩,hc⟩
  simp at *
  omega

/-- The root frame is obtained from both logical corners. -/
@[simp] theorem Box.snap_frame (b : Box) (s : Scale) (o : Point) :
    (b.snap s o).frame = s.snapRectAt o b.bounds := by rw [Box.snap]

/-- The tree traversal preserves the array order and the unsnapped origin
for the recursive call. -/
theorem Box.snap_children (b : Box) (s : Scale) (o : Point) :
    (b.snap s o).children = b.children.map (fun p => p.box.snap s (o + p.origin)) := by
  rw [Box.snap]
  simp

/-- Child frames are the snaps of the original parent-local frames. -/
theorem Box.snap_frames (b : Box) (s : Scale) (o : Point) :
    (b.snap s o).children.map DeviceBox.frame =
      b.children.map (fun p => s.snapRectAt o p.frame) := by
  rw [snap_children,Array.map_map]
  congr 1
  funext p
  simp only [Function.comp_apply, snap_frame, Scale.snapRectAt, bounds, w, h, Placed.frame,
    GRect.ofOriginSize, GPoint.add_x, GPoint.add_y, GRect.mk.injEq]
  have hz (a : Len) : a + 0 = a := by
    exact congrArg Len.mk (Int.add_zero a.units)
  have ha (a b c : Len) : a + b + c = a + (b + c) := by coord_omega Len
  simp only [hz, ha, and_self]

/-- Traverse logical child indices, retaining the accumulated logical origin. -/
def Box.locate (b : Box) (o : Point) : List Nat → Option (Point × Box)
  | [] => some (o,b)
  | i :: is => match b.children[i]? with
    | none => none
    | some p => p.box.locate (o + p.origin) is

/-- Traverse the same child indices on the snapped tree. -/
def DeviceBox.locate (b : DeviceBox) : List Nat → Option DeviceBox
  | [] => some b
  | i :: is => match b.children[i]? with
    | none => none
    | some child => child.locate is

/-- Every index path reaches the snapped version of the same logical subtree, or
fails at the same missing child. -/
theorem Box.locate_snap (b : Box) (s : Scale) (o : Point) (path : List Nat) :
    (b.snap s o).locate path = (b.locate o path).map (fun (p,c) => c.snap s p) := by
  induction path generalizing b o with
  | nil => rfl
  | cons i is ih =>
    rw [DeviceBox.locate, Box.locate, snap_children, Array.getElem?_map]
    cases b.children[i]? with
    | none => rfl
    | some c => exact ih c.box (o + c.origin)

namespace Scale

/-- A common parent translation preserves the order of snapped edges. -/
theorem edge_add_mono (s : Scale) (d : Len) {x y : Len} (h : x ≤ y) :
    s.edge (d + x) ≤ s.edge (d + y) := s.edge_mono (by coord_omega Len)

/-- Empty frames stay empty, even under magnification. -/
theorem snapRectAt_empty (s : Scale) (o : Point) {r : Rect} (h : r.IsEmpty) :
    (s.snapRectAt o r).IsEmpty :=
  h.imp (s.edge_add_mono o.x) (s.edge_add_mono o.y)

/-- Containment survives snapping even when a frame collapses to zero pixels. -/
theorem snapRectAt_subset (s : Scale) (o : Point) {r t : Rect} (h : r ⊆ t) :
    s.snapRectAt o r ⊆ s.snapRectAt o t := by
  by_cases he : r.IsEmpty
  · exact fun p hp => ((GRect.isEmpty_iff _).mp (s.snapRectAt_empty o he) p hp).elim
  have hb : t.x0 ≤ r.x0 ∧ r.x1 ≤ t.x1 ∧ t.y0 ≤ r.y0 ∧ r.y1 ≤ t.y1 := by
    unfold GRect.IsEmpty at he
    have ha := @h ⟨r.x0,r.y0⟩
    have hx := @h ⟨max r.x0 t.x1,r.y0⟩
    have hy := @h ⟨r.x0,max r.y0 t.y1⟩
    unfold GRect.contains at ha hx hy
    coord_omega Len
  have h₁ := s.edge_add_mono o.x hb.1
  have h₂ := s.edge_add_mono o.x hb.2.1
  have h₃ := s.edge_add_mono o.y hb.2.2.1
  have h₄ := s.edge_add_mono o.y hb.2.2.2
  intro p hp
  simp only [snapRectAt, GRect.contains] at hp ⊢
  omega

/-- Any pair of disjoint logical frames remains disjoint in device coordinates. -/
theorem snapRectAt_disjoint (s : Scale) (o : Point) {r t : Rect}
    (h : ∀ p, ¬ (r.contains p ∧ t.contains p)) (q : IPoint) :
    ¬ ((s.snapRectAt o r).contains q ∧ (s.snapRectAt o t).contains q) := by
  by_cases hr : r.IsEmpty
  · exact fun hq => (GRect.isEmpty_iff _).mp (s.snapRectAt_empty o hr) q hq.1
  by_cases ht : t.IsEmpty
  · exact fun hq => (GRect.isEmpty_iff _).mp (s.snapRectAt_empty o ht) q hq.2
  have hsep : r.x1 ≤ t.x0 ∨ t.x1 ≤ r.x0 ∨ r.y1 ≤ t.y0 ∨ t.y1 ≤ r.y0 := by
    have hw := h ⟨max r.x0 t.x0, max r.y0 t.y0⟩
    unfold GRect.contains at hw
    unfold GRect.IsEmpty at hr ht
    coord_omega Len
  have hs := hsep.imp (s.edge_add_mono o.x) (Or.imp (s.edge_add_mono o.x)
    (Or.imp (s.edge_add_mono o.y) (s.edge_add_mono o.y)))
  simp only [snapRectAt,GRect.contains]
  omega

end Scale

/-- Resolve one snapped child from an original index, without an extra index proof. -/
theorem Box.snap_child (b : Box) (s : Scale) (o : Point) {i : Nat} {p : Placed Box}
    (h : b.children[i]? = some p) :
    ((b.snap s o).children[i]?).map DeviceBox.frame = some (s.snapRectAt o p.frame) := by
  rw [← Array.getElem?_map, snap_frames, Array.getElem?_map,h]
  rfl

end LeanGtk
