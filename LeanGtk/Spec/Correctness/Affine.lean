import LeanGtk.Core.Affine

/-!
# Affine maps over ℚ (Plan.md §3.5, §4.2 G-2)

Statements about `Aff` (exact rational affine maps, `Core/Affine.lean`, ported from safe-pdf).
Composition is written in diagram order: `t₁ ≫ t₂` applies `t₁` first, then `t₂`; it is the
row-vector matrix product `t₁ * t₂`. `t⁻¹` is `Aff.inv`, the inverse formula, which is an
inverse whenever the determinant `Aff.det t` is not zero.
-/

local infixl:70 " ≫ " => LeanGtk.Aff.mul

namespace LeanGtk.Spec

open LeanGtk

/-- PRIMARY SPEC
Applying a composed transform to a point is the same as applying the first transform and then
the second: `apply (t₁ ≫ t₂) p = apply t₂ (apply t₁ p)`, exactly, for every rational affine map
and point (G-2). -/
def aff_apply_comp : Prop :=
  ∀ (t₁ t₂ : Aff) (p : Pt), Aff.apply (t₁ ≫ t₂) p = Aff.apply t₂ (Aff.apply t₁ p)

/-- PRIMARY SPEC
Composing affine maps is associative: grouping a chain of three transforms either way gives
the same transform (G-2). -/
def aff_comp_assoc : Prop :=
  ∀ t₁ t₂ t₃ : Aff, (t₁ ≫ t₂) ≫ t₃ = t₁ ≫ (t₂ ≫ t₃)

/-- PRIMARY SPEC
The identity transform composed before any transform leaves it unchanged (G-2). -/
def aff_id_comp : Prop :=
  ∀ t : Aff, Aff.id ≫ t = t

/-- PRIMARY SPEC
The identity transform composed after any transform leaves it unchanged (G-2). -/
def aff_comp_id : Prop :=
  ∀ t : Aff, t ≫ Aff.id = t

/-- PRIMARY SPEC
For a transform with non-zero determinant, applying the transform and then its inverse gives
back the original point exactly: `apply t⁻¹ (apply t p) = p` (G-2). -/
def aff_inv_apply_apply : Prop :=
  ∀ (t : Aff) (p : Pt), Aff.det t ≠ 0 → Aff.apply t⁻¹ (Aff.apply t p) = p

/-- PRIMARY SPEC
For a transform with non-zero determinant, applying the inverse and then the transform gives
back the original point exactly: `apply t (apply t⁻¹ q) = q` (G-2). -/
def aff_apply_inv_apply : Prop :=
  ∀ (t : Aff) (q : Pt), Aff.det t ≠ 0 → Aff.apply t (Aff.apply t⁻¹ q) = q

end LeanGtk.Spec
