import LeanGtk.Layout.Snap

/-! # Snapping preserves layout geometry (Plan.md §4.5 L-13, §4.2 G-3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Every logical child path selects the same device subtree as snapping that subtree
at the exact accumulated origin. All child frames snap in source order (L-13). -/
def snapping_tree : Prop :=
  ∀ (s : Scale) (o : Point) (b : Box) (path : List Nat),
    (b.snap s o).locate path = (b.locate o path).map (fun (p,c) => c.snap s p) ∧
    (b.snap s o).children.map DeviceBox.frame =
      b.children.map (fun p => s.snapRectAt o p.frame)

/-- PRIMARY SPEC
Each actual snapped child of an L-2 parent fits its device frame, or the parent's
clipping or overflow exception persists (L-13). -/
def snapping_inside : Prop :=
  ∀ (s : Scale) (o : Point) (b : Box),
    (∀ p ∈ b.children, p.frame ⊆ b.bounds ∨ b.clip = true ∨ b.overflow = true) →
    ∀ d ∈ (b.snap s o).children,
      d.frame ⊆ (b.snap s o).frame ∨ (b.snap s o).clip = true ∨ (b.snap s o).overflow = true

/-- PRIMARY SPEC
For any two indexed siblings with disjoint logical frames, the corresponding
device frames are disjoint, including grid siblings separated on either axis (L-13). -/
def snapping_siblings : Prop :=
  ∀ (s : Scale) (o : Point) (b : Box) (i j : Nat) (p q : Placed Box) (u v : DeviceBox),
    b.children[i]? = some p → b.children[j]? = some q →
    (b.snap s o).children[i]? = some u → (b.snap s o).children[j]? = some v →
    (∀ x, ¬ (p.frame.contains x ∧ q.frame.contains x)) →
    ∀ x, ¬ (u.frame.contains x ∧ v.frame.contains x)

/-- PRIMARY SPEC
On either axis, ordered edges stay ordered and the device gap is the difference
of the snapped endpoints. A shared edge gives an exact zero gap (G-3, L-13). -/
def snapping_spacing : Prop :=
  ∀ (s : Scale) (o : Point) (r t : Rect),
    let a := s.snapRectAt o r
    let b := s.snapRectAt o t
    (r.x1 ≤ t.x0 → a.x1 ≤ b.x0 ∧
      b.x0 - a.x1 = s.edge (o.x + t.x0) - s.edge (o.x + r.x1) ∧
      (r.x1 = t.x0 → a.x1 = b.x0)) ∧
    (r.y1 ≤ t.y0 → a.y1 ≤ b.y0 ∧
      b.y0 - a.y1 = s.edge (o.y + t.y0) - s.edge (o.y + r.y1) ∧
      (r.y1 = t.y0 → a.y1 = b.y0))

end LeanGtk.Spec
