import LeanGtk.Layout.Grid

/-! # Grid geometry and actual child frames (Plan.md §4.5 L-3, L-12)

A checked placement rejects any two rectangles sharing a track on both axes.
Spans in different rows may use the same columns, and vice versa.
-/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
The sum of all track widths and the effective interior gaps fits the laid-out
grid width. The corresponding row total fits its height (L-12). -/
def grid_budget : Prop :=
  ∀ (g : Grid) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints),
    let b := layout (.ofLayout g ns) e c
    let r := g.resolved ns e c
    r.x.lengths.sum + r.x.gap * (g.columns.size - 1) ≤ b.w.units.toNat ∧
    r.y.lengths.sum + r.y.gap * (g.rows.size - 1) ≤ b.h.units.toNat

/-- PRIMARY SPEC
Every assigned child in the actual layout covers its complete span, including
exactly the internal gaps. Its frame fits the parent, including in RTL (L-12). -/
def grid_span : Prop :=
  ∀ (g : Grid) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints),
    let b := layout (.ofLayout g ns) e c
    let r := g.resolved ns e c
    ∀ (i : Nat) (v : GridCell), i < ns.length → g.cells[i]? = some v →
      ∃ frame : Rect, b.children[i]?.map Placed.frame = some frame ∧
        frame = r.frame g.rtl v ∧ frame ⊆ b.bounds ∧
        frame.width.units = ((r.x.lengths.drop v.column).take v.columns).sum +
          r.x.gap * (v.columns - 1 : Nat) ∧
        frame.height.units = ((r.y.lengths.drop v.row).take v.rows).sum +
          r.y.gap * (v.rows - 1 : Nat)

/-- PRIMARY SPEC
All actual sibling rectangles are pairwise disjoint, regardless of the order of
the cell declarations, track pressure or writing direction (L-3, L-12). -/
def grid_disjoint : Prop :=
  ∀ (g : Grid) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints),
    (layout (.ofLayout g ns) e c).children.toList.Pairwise
      (fun a b => ∀ p, ¬ (a.frame.contains p ∧ b.frame.contains p))

/-- PRIMARY SPEC
The two endpoints at each internal track boundary leave precisely one effective
gap. Separated spans leave at least that much space (L-3). -/
def grid_gaps : Prop :=
  ∀ (t : Grid.Tracks) (i j : Nat), 0 < i → i ≤ j → j ≤ t.lengths.length →
    t.stop t.cuts i + t.gap ≤ t.start t.cuts j ∧
      (i = j → t.stop t.cuts i + t.gap = t.start t.cuts j)

end LeanGtk.Spec
