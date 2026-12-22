import LeanGtk.Layout.Target

/-!
# Interactive target sizing contracts (Plan.md §4.5 L-9)

These statements concern the outer area allocated to a target wrapper.
The control and theme audit in task 8.14 checks adoption by built-in controls.
-/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Whenever the parent admits the target minimum, placement succeeds with the actual
layout pass and the resulting frame is at least 24 × 24 logical pixels (L-9).
The original constraints continue to hold (L-1). -/
def target_layout : Prop :=
  ∀ (n : LayoutNode) (e : LayoutEnv) (c : Constraints) (a : Alignment),
    c.maxW.admits 24 → c.maxH.admits 24 →
    let p := layoutPass (n.minimumTarget a) e c
    Target.place n e c a = .ok p ∧ c.Fits p.box.size ∧ 24 ≤ p.box.w ∧ 24 ≤ p.box.h

/-- PRIMARY SPEC
A parent with either maximum below 24 admits no compliant size. Placement returns
the explicit incompatibility error and never relaxes the parent's constraints (L-9). -/
def target_incompatible : Prop :=
  ∀ (n : LayoutNode) (e : LayoutEnv) (c : Constraints) (a : Alignment),
    ¬(c.maxW.admits 24 ∧ c.maxH.admits 24) →
    Target.place n e c a = .error Target.incompatible ∧
      ∀ s : Size, c.Fits s → ¬(24 ≤ s.w ∧ 24 ≤ s.h)

/-- PRIMARY SPEC
A successful audit of any measured box is equivalent to satisfying both the
original proposal and the two logical target dimensions.
A feasible proposal with a defective result yields a specific failure (L-9). -/
def target_audit : Prop :=
  ∀ (c : Constraints) (b : Box),
    (Target.check c b = .ok () ↔ c.Fits b.size ∧ 24 ≤ b.w ∧ 24 ≤ b.h) ∧
    (Target.Admits c → ¬c.Fits b.size → Target.check c b = .error Target.outside) ∧
    (Target.Admits c → c.Fits b.size → ¬(24 ≤ b.w ∧ 24 ≤ b.h) →
      Target.check c b = .error Target.undersized)

/-- SECONDARY SPEC
Both minimum and natural requests carry the target minimum to ancestors before
the layout pass (L-9). -/
def target_intrinsics : Prop :=
  ∀ (n : LayoutNode) (e : LayoutEnv) (a : Alignment),
    let x := (n.minimumTarget a).intrinsic e
    24 ≤ x.minimum.w ∧ 24 ≤ x.minimum.h ∧ 24 ≤ x.natural.w ∧ 24 ≤ x.natural.h

end LeanGtk.Spec
