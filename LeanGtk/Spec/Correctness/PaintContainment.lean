import LeanGtk.Tree.Paint

/-! # Raster containment of retained nodes (Plan.md §4.5 L-2, §4.3 R-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
The emitted list passes validation, keeps the node's identity and snapped frame,
and confines every subtree to all applicable layout clips, including the clip
already inherited when painting starts at an interior node (L-2). -/
def paint_containment : Prop :=
  ∀ (μ : Type) (lim : Limits) (t : LaidOut μ lim) (scale : Scale) (out : PaintedTree),
    t.paint scale = .ok out →
    out.displayList.WellFormed lim ∧ out.root.id = t.id ∧
    out.root.frame = scale.snapRectAt ⟨0,0⟩ t.frame ∧
    ∀ (path : List Nat) (u : PaintedTree), out.locate path = some u →
      u.visualBounds ⊆ out.visualBounds ∧
      (t.box.clip → u.visualBounds ⊆ scale.snapRectAt ⟨0,0⟩ t.frame) ∧
      (∀ r, t.clip = some r → u.visualBounds ⊆ scale.snapRectAt ⟨0,0⟩ r)

/-- PRIMARY SPEC
Every pixel changed by the actual renderer is in the node's computed visual
extent. The prepared masks produce exactly the reference bytes (L-2, R-1). -/
def paint_raster : Prop :=
  ∀ (t : PaintedTree) (clip : IRegion) (s : Surface),
    t.render clip s = render t.displayList clip s ∧
    ∀ p : Px, (t.render clip s).get p.1 p.2 ≠ s.get p.1 p.2 →
      t.visualBounds.contains ⟨p.1,p.2⟩

/-- PRIMARY SPEC
Each child paint is embedded using the same bounds as lookup. Every descendant
of a clipping node lies within that node's device frame (L-2). -/
def paint_ancestor : Prop :=
  ∀ t : PaintedTree, t.displayList = .clip (.rect t.visualBounds)
    (PaintedTree.group t.root.opacity (t.root.own ++
      t.root.children.toList.map fun c => (PaintedTree.mk c (some t.visualBounds)).displayList)) ∧
    ∀ (path : List Nat) (u : PaintedTree), t.locate path = some u →
      t.root.clips → u.visualBounds ⊆ t.root.frame

end LeanGtk.Spec
