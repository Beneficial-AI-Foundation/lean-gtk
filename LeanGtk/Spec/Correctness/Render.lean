import LeanGtk.Graphics.Render

/-! # Reference rendering (Plan.md §4.3 R-0, R-1) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Spec

/-- PRIMARY SPEC
At every pixel in both the clip and the surface, the renderer applies the display list's
colour function to the initial pixel. Every other pixel keeps its original colour (R-0). -/
def render_eq_denote : Prop :=
  ∀ (d : DisplayList) (clip : IRegion) (s : Surface) (p : Px),
    (render d clip s).get p.1 p.2 =
      if clip.contains ⟨p.1, p.2⟩ ∧ s.InB p.1 p.2 then ⟦d⟧ p (s.get p.1 p.2)
      else s.get p.1 p.2

/-- PRIMARY SPEC
No draw can change a pixel outside the assigned clip, regardless of nested transforms,
clips or opacity groups (R-1). -/
def render_outside_clip : Prop :=
  ∀ (d : DisplayList) (clip : IRegion) (s : Surface) (p : Px),
    ¬ clip.contains ⟨p.1, p.2⟩ → (render d clip s).get p.1 p.2 = s.get p.1 p.2

/-- SECONDARY SPEC
Rendering preserves both dimensions and the premultiplied colour invariant on the output
buffer (R-0, R-6 (b)). -/
def render_preserves_surface : Prop :=
  ∀ (d : DisplayList) (clip : IRegion) (s : Surface),
    (render d clip s).w = s.w ∧ (render d clip s).h = s.h ∧
      (s.Premul → (render d clip s).Premul)

end LeanGtk.Spec
