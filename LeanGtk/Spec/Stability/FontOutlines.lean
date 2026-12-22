import LeanGtk.Text.Font.Outline

/-! # Bounds on expanded TrueType glyphs (Plan.md §4.4 T-5) -/

namespace LeanGtk.Spec

open Sfnt.Glyf

/-- PRIMARY SPEC
An accepted outline has a valid id and at most the configured number of original points.
Its exact quadratic path has at most three commands per point, including move and close.
The reported totals include sibling visits and repeated record bytes (T-5). -/
def outline_bounds : Prop :=
  ∀ (lim : Limits) (n : Nat) (f : Font lim n) (gid : Nat) (o : Outline lim n gid),
    f.outline gid = .ok o →
    gid < n ∧ numPoints o.contours ≤ lim.glyphPoints ∧
    o.path.cmds = o.contours.flatMap contourSegs ∧ o.path.cmds.size ≤ 3 * numPoints o.contours ∧
    0 < o.work.calls ∧ o.work.calls ≤ maxOutlineCalls ∧ o.work.bytes ≤ lim.fontBytes

/-- PRIMARY SPEC
Every successful recursive visit has remaining depth, a fresh id on the active path,
and an unspent visit allowance, including visits to empty records (T-5). -/
def outline_visit : Prop :=
  ∀ (lim : Limits) (n : Nat) (f : Font lim n) (d : Nat) (v : List Nat) (w : Work)
    (gid : Nat) (e : Expansion), outlineAux f d v w gid = .ok e →
    0 < d ∧ gid ∉ v ∧ w.calls < maxOutlineCalls

end LeanGtk.Spec
