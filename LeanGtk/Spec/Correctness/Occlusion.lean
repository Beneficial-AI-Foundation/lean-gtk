import LeanGtk.Tree.Fast.Cull

/-! # Sound occlusion selection (Plan.md §4.3 R-5, §8.4 P-1) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Every recognized cover is independent of the backdrop throughout the
requested rectangle. Every shortened command list agrees with the original
on that rectangle for arbitrary backdrops (R-5). -/
def occlusion_select : Prop :=
  ∀ (d : DisplayList) (view : IRect) (p : Px), view.contains ⟨p.1,p.2⟩ →
    (Occlusion.covers view d → d.opaqueRegion p) ∧
    ∀ out, Occlusion.select? d view = some out → ∀ bg, ⟦out⟧ p bg = ⟦d⟧ p bg

/-- PRIMARY SPEC
Occlusion selection preserves all rendered bytes for fresh frames and
incremental rendering over premultiplied surfaces, for any clip (R-5, P-1). -/
def occlusion_render : Prop :=
  ∀ (t : PaintedTree) (clip : IRegion),
    (∀ s hp, Occlusion.renderPremul t clip s hp = Spans.renderPremul t clip s hp) ∧
    (∀ w h bg, Occlusion.renderFresh t clip w h bg = Spans.renderFresh t clip w h bg)

end LeanGtk.Spec
