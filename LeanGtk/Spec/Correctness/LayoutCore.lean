import LeanGtk.Layout.Lawful

/-! # Global guarantees for layout policies (Plan.md §4.5 L-1, L-2, L-5, L-6, L-14) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
The returned size respects both axes of the proposal for every tree and environment (L-1). -/
def layout_size : Prop :=
  ∀ node e c, Constraints.Fits c (layout node e c).size

/-- PRIMARY SPEC
Every child frame is contained or flagged. Every non-fitting placement records its
local bounds and frame, even under clipping. The same checks hold recursively with
the full diagnostic log, for every proposal consumed by the tree (L-2, layout part). -/
def layout_containment : Prop :=
  ∀ node e c,
    let b := layout node e c
    let ds := (layoutPass node e c).diagnostics
    LayoutValid c ds b ∧ ∀ p ∈ b.children,
      (p.frame ⊆ b.bounds ∨ b.overflow = true) ∧
      (¬p.Fits b.bounds → b.overflow = true ∧ LayoutOverflow.mk b.bounds p.frame ∈ ds)

/-- PRIMARY SPEC
Cached and fresh results agree, including diagnostics and counters. Repeating
layout with the resulting cache leaves the entire entry unchanged (L-5). -/
def layout_cache : Prop :=
  ∀ node e c cache,
    let entry := layoutCached node e c cache
    entry.pass = layoutPass node e c ∧ layoutCached node e c (some entry) = entry

/-- PRIMARY SPEC
The number of layout calls equals the input node count. Minimum and natural
measurements together cost at most two intrinsic queries per node per axis (L-6). -/
def layout_linear : Prop :=
  ∀ node e c, (layoutPass node e c).calls = node.count ∧
    (layoutPass node e c).intrinsicQueries ≤ 2 * node.count

/-- PRIMARY SPEC
Lawful policies and arbitrary checked policies both supply one proposal per child,
preserve the completed children in order and meet size and overflow obligations (L-14). -/
def layout_custom : Prop :=
  (∀ (α : Type) [Layout α] [LawfulLayout α] (a : α) xs c,
    (Layout.layout a xs c).Sound xs c) ∧
  (∀ (α : Type) [Layout α] (a : α) xs c,
    (Layout.layout (Layout.clamped.mk a) xs c).Sound xs c)

end LeanGtk.Spec
