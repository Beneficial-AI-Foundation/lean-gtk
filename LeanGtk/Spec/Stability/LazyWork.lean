import LeanGtk.Widgets.Fast.Lazy

/-! # Virtual list work and clipping (Plan.md §4.7 V-11, §8.4 S2) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Spec
open LazyRows LazyRows.Fast DisplayList

/-- PRIMARY SPEC
The installed LazyVStack painter emits exactly the measured one-column
display list. Every pixel, including the clipped edges of partial rows,
agrees with eager painting on every backdrop (V-11, P-1). -/
def lazyWork_draw : Prop :=
  ∀ {μ : Type} count height size paint offset (adjust : Option (Adjustment → Option μ))
    label frame scale ink,
    let l := Fast.layout count height offset frame scale
    let view := LazyVStack count height size paint offset adjust label
    view.one.props.draw.map (fun f => f frame scale ink) = some (measured l paint).1 ∧
      ∀ p c, ⟦(measured l paint).1⟧ p c = ⟦l.eager paint⟧ p c

/-- PRIMARY SPEC
Generate exactly the rows with vertical overlap in the viewport, once
each. Count one index, one painter invocation and two clips per row
plus the viewport clip. Even a deep scroll costs at most the rounded-up
viewport in rows plus one extra row, excluding painter internals (V-11). -/
def lazyWork_bound : Prop :=
  ∀ count height offset frame scale paint,
    let l := Fast.layout count height offset frame scale
    let w := (measured l paint).2
    (∀ i, i ∈ l.visible ↔ i < count ∧ frame.y0 < frame.y1 ∧
      l.top i < frame.y1 ∧ frame.y0 < l.top (i+1)) ∧
    l.visible.Nodup ∧ w = ⟨l.visible.length,l.visible.length,2*l.visible.length+1⟩ ∧
    w.calls ≤ ((frame.y1-frame.y0).toNat + l.stride - 1) / l.stride + 1

end LeanGtk.Spec
