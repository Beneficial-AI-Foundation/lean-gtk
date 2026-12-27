import LeanGtk.Graphics.Fast.Layers

/-! # Retained animation layers (Plan.md §4.3 R-6, R-7, §8.4 P-1, P-3) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Spec
open Layers

/-- PRIMARY SPEC
Every accepted layer hit gives the same pixel as rendering the new
subtree on clear at its current device coordinates (P-3, R-7). -/
def layers_hit : Prop :=
  ∀ e r body, accepts e r body → ∀ x y, r.contains ⟨x,y⟩ →
    e.image.get (x-r.x0) (y-r.y0) = ⟦body⟧ (x,y) .transparent

/-- PRIMARY SPEC
One composite of the prepared source applies group opacity once and
preserves all other premultiplied pixels (P-1, R-6). -/
def layers_composite : Prop :=
  ∀ {d} (p : Prepared d) region s, s.Premul → p.composite region s = render d region s

/-- PRIMARY SPEC
A successful batch paints its children in order with exact bytes and
retains at most the supplied pixel-byte budget (P-1, P-3). -/
def layers_batch : Prop :=
  ∀ lim budget old region s hp ds out,
    render? lim budget old region s hp ds = some out →
    out.surface = render (.container ds) region s ∧ bytes out.cache ≤ budget

/-- PRIMARY SPEC
With a moving root clip and outer damage, the accepted tree output equals
a fresh render on the same input and the cache stays within the supplied
pixel-byte budget (P-1, P-3, R-7). -/
def layers_paint : Prop :=
  ∀ lim budget old region s hp d out,
    paint? lim budget old region s hp d = some out →
    out.surface = render d region s ∧ bytes out.cache ≤ budget

end LeanGtk.Spec
