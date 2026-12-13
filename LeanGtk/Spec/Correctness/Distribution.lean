import LeanGtk.Layout.Distribute

/-! # Stack allocation laws (Plan.md §4.5 L-4) -/

namespace LeanGtk.Spec

open Distribute

/-- PRIMARY SPEC
With room for all minima and gaps the issued sizes fit the requested extent. With
positive total flex they fill it exactly, down to the last 1/64 px (L-4). -/
def distribution_fit : Prop :=
  ∀ (xs : List Demand) (a g : Len), required xs g ≤ a.units.toNat →
    occupied (allocate xs a g) g ≤ a.units.toNat ∧
    (0 < total Demand.flex xs → occupied (allocate xs a g) g = a.units.toNat)

/-- PRIMARY SPEC
The source demand and index survive priority sorting. Every child receives its
nonnegative minimum, and only flexible children can exceed natural size (L-4). -/
def distribution_children : Prop :=
  ∀ (xs : List Demand) (a g : Len),
    (allocate xs a g).map Grant.item = xs.zipIdx ∧
    ∀ r ∈ allocate xs a g, r.item.1.base ≤ r.units ∧
      (r.item.1.flex = 0 → r.units ≤ r.item.1.base + r.item.1.want)

/-- PRIMARY SPEC
For any processing prefix, flex bonuses are the quotient of the prefix's exact share.
The residual carried to later children is the remainder modulo the total weight (L-4). -/
def distribution_remainder : Prop :=
  ∀ (b s w : Nat) (is rest : List Item), 0 < w →
    let bonus := (((issue b s w (is ++ rest)).take is.length).map Grant.bonus).sum
    let exactUnits := s * total Demand.flex (is.map Prod.fst)
    bonus * w + exactUnits % w = exactUnits ∧ exactUnits % w < w

/-- SECONDARY SPEC
On overflow all minima and gaps are preserved. A rigid stack stops at its natural
extent when there is room for it (L-4). -/
def distribution_extremes : Prop :=
  ∀ (xs : List Demand) (a g : Len),
    (a.units.toNat < required xs g → occupied (allocate xs a g) g = required xs g) ∧
    (total Demand.flex xs = 0 → natural xs g ≤ a.units.toNat →
      occupied (allocate xs a g) g = natural xs g)

end LeanGtk.Spec
