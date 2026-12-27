import LeanGtk.Graphics.Denote

/-! # Display-list algebra (Plan.md §4.0, §4.3 R-0, R-1, R-6 (d)) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Spec

open DisplayList

/-- PRIMARY SPEC
An opacity group paints its contents onto a transparent layer, scales all four channels of
that layer by the group opacity and composites it once over the background (R-6 (d)). -/
def opacity_group_layer : Prop :=
  ∀ (alpha : UInt8) (d : DisplayList) (p : Px) (dst : Rgba),
    ⟦opacityGroup alpha d⟧ p dst = over₈ ((⟦d⟧ p Rgba.transparent).modulate alpha) dst

/-- SECONDARY SPEC
A container paints children back to front. Splitting the list at any point and painting the
two halves in order leaves the pixel result unchanged (R-0). -/
def container_composition : Prop :=
  ∀ (xs ys : List DisplayList) (p : Px) (dst : Rgba),
    ⟦container (xs ++ ys)⟧ p dst = ⟦container ys⟧ p (⟦container xs⟧ p dst)

/-- SECONDARY SPEC
A rectangular display-list clip preserves every pixel outside and paints the child without
attenuation inside the half-open rectangle (R-1). -/
def rectangular_clip : Prop :=
  ∀ (r : IRect) (d : DisplayList) (p : Px) (dst : Rgba),
    ⟦clip (.rect r) d⟧ p dst = if r.contains ⟨p.1, p.2⟩ then ⟦d⟧ p dst else dst

end LeanGtk.Spec
