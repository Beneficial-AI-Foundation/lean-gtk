import LeanGtk.Layout.Stack

/-! # Linear stack layout laws (Plan.md §4.5 L-3, L-4)

The laws below apply to rows and columns. A depth stack deliberately overlaps
layers, so its obligations are the standard lawful layout and child-order laws.
-/

namespace LeanGtk.Spec

open Distribute LinearStack

/-- PRIMARY SPEC
In the actual layout every earlier frame ends at least one gap before every later
frame begins, measured from the leading edge. No logical point belongs to both
frames. This includes overfull rows and right-to-left placement (L-3). -/
def stack_order : Prop :=
  ∀ (s : LinearStack) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints),
    let b := layout (s.node ns) e c
    b.children.toList.Pairwise (fun p q =>
      s.stop b p + max 0 s.spacing ≤ s.start b q ∧
      ∀ x, ¬ (p.frame.contains x ∧ q.frame.contains x))

/-- PRIMARY SPEC
Any two adjacent measured siblings are separated by exactly the requested
nonnegative spacing. Flex surplus is reflected in their sizes (L-3). -/
def stack_spacing : Prop :=
  ∀ (s : LinearStack) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints),
    let b := layout (s.node ns) e c
    ∀ left p q right, b.children.toList = left ++ p :: q :: right →
      s.start b q = s.stop b p + max 0 s.spacing

/-- PRIMARY SPEC
Ordered, placed main lengths equal the issued grants, including all carried
remainders. Their total including gaps matches the allocation exactly (L-4). -/
def stack_grants : Prop :=
  ∀ (s : LinearStack) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints),
    let b := layout (s.node ns) e c
    let gs := s.grants (summaries ns e) c
    b.children.toList.map (fun p => s.axis.main p.box.size) = gs.map Grant.size ∧
      s.used b = occupied gs s.spacing

/-- PRIMARY SPEC
When minima and gaps fit, the actual child sizes plus all gaps fit both the
available extent and the returned parent. Positive flex uses every available
logical subpixel, and the parent is exactly that long (L-4). -/
def stack_fill : Prop :=
  ∀ (s : LinearStack) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints),
    let xs := summaries ns e
    let ds := s.demands xs
    let a := s.available xs c
    let b := layout (s.node ns) e c
    required ds s.spacing ≤ a.units.toNat →
      s.used b ≤ a.units.toNat ∧ s.used b ≤ (s.axis.main b.size).units.toNat ∧
      (0 < total Demand.flex ds → s.used b = a.units.toNat ∧ s.axis.main b.size = a)

end LeanGtk.Spec
